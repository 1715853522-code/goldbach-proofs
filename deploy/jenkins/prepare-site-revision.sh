#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 3 || ! $1 =~ ^[a-f0-9]{40}$ ]]; then
  echo "Usage: $0 <full commit SHA> <empty output directory> <trusted check-site.sh>" >&2
  exit 2
fi
sha=$1
output=$(realpath "$2")
checker=$(realpath "$3")
test -f "$checker"
test -z "$(ls -A -- "$output")"

# Reuse a persistent blobless sparse-checkout cache so repeated catalogue/site/import checks
# only fetch changed blobs instead of re-downloading Migrated (0.9 GB), Conjectures (270 MB),
# and research/reference-proofs (31 MB) on every revision. Note: tests run by check-site.sh,
# run-catalogue-revision.sh, run-grh-revision.sh, and register_proof_imports.py must not depend
# on files inside those three excluded directories.
cache=""
for candidate in "${GOLDBACH_SITE_GIT_CACHE:-}" /opt/goldbach-ci/site-replay/.site-cache /opt/goldbach-ci/proof-bases/.site-cache; do
  [[ -n "$candidate" ]] || continue
  parent=$(dirname "$candidate")
  if [[ -d "$parent" && -w "$parent" ]]; then
    cache="$candidate"
    break
  fi
done

work=""
cleanup() {
  if [[ -n "$work" && -d "$work" ]]; then
    rm -rf -- "$work"
  fi
}
trap cleanup EXIT

if [[ -n "$cache" ]]; then
  repo="$cache"
  lockfile="${cache}.lock"
else
  work=$(mktemp -d)
  repo="$work/repo"
  lockfile="$work/repo.lock"
fi

SPARSE_RULES=$'/*\n!/lean/Migrated/\n!/lean/Conjectures/\n!/research/reference-proofs/\n'

git_safe() {
  GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 \
    git -c core.hooksPath=/dev/null -c credential.helper= -c submodule.recurse=false \
        --literal-pathspecs "$@"
}

(
  flock -x 9
  if [[ ! -f "$repo/.git/HEAD" ]]; then
    rm -rf -- "$repo"
    git_safe init --quiet "$repo"
    git_safe -C "$repo" remote add origin "https://github.com/CGandGameEngineLearner/goldbach-proofs.git"
    git_safe -C "$repo" config remote.origin.promisor true
    git_safe -C "$repo" config remote.origin.partialclonefilter blob:none
    git_safe -C "$repo" sparse-checkout init --no-cone >/dev/null
  else
    # Exclusive flock is held, so any leftover git lock file is from a killed prior run.
    rm -f -- "$repo/.git/index.lock" "$repo/.git/shallow.lock" "$repo/.git/HEAD.lock" \
             "$repo/.git/refs/site-cache/last.lock" "$repo/.git/packed-refs.lock"
  fi
  sparse_file="$repo/.git/info/sparse-checkout"
  if [[ ! -f "$sparse_file" ]] || [[ "$(cat "$sparse_file")" != "${SPARSE_RULES%$'\n'}" ]]; then
    git_safe -C "$repo" sparse-checkout set --no-cone '/*' '!/lean/Migrated/' '!/lean/Conjectures/' '!/research/reference-proofs/' >/dev/null
  fi
  if ! git_safe -C "$repo" cat-file -e "${sha}^{commit}" 2>/dev/null; then
    git_safe -C "$repo" fetch --quiet --no-tags --depth=1 --filter=blob:none origin "$sha"
  fi
  git_safe -C "$repo" update-ref refs/site-cache/last "$sha"
  git_safe -C "$repo" checkout --quiet --force --detach "$sha"
  git_safe -C "$repo" clean -fdx --quiet
  test "$(git_safe -C "$repo" rev-parse HEAD)" = "$sha"

  # Keep the layout and commit header expected by the existing Jenkins jobs.
  python3 - "$sha" "$repo" "$output/source.tar" <<'PY'
import os
import sys
import tarfile

sha, root, output = sys.argv[1:]
with tarfile.open(output, "w", pax_headers={"comment": sha}) as destination:
    for entry in sorted(os.listdir(root)):
        if entry == ".git":
            continue
        destination.add(os.path.join(root, entry), arcname=entry, recursive=True)
PY
) 9>"$lockfile"

test "$(git get-tar-commit-id < "$output/source.tar")" = "$sha"
install -m 644 "$checker" "$output/check-site.sh"
