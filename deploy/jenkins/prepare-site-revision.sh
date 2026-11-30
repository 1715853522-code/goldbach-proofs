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

# The repository carries the Migrated snapshot (about 0.8 GB of sources). Downloading the whole
# archive costs about a gigabyte per revision and regularly exceeds the time limit on the relay,
# so fetch the commit without blobs and check out everything except that snapshot.
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
repo="$work/repo"
git init --quiet "$repo"
git -C "$repo" remote add origin "https://github.com/CGandGameEngineLearner/goldbach-proofs.git"
git -C "$repo" config remote.origin.promisor true
git -C "$repo" config remote.origin.partialclonefilter blob:none
git -C "$repo" fetch --quiet --depth=1 --filter=blob:none origin "$sha"
git -C "$repo" sparse-checkout init --no-cone >/dev/null
git -C "$repo" sparse-checkout set --no-cone '/*' '!/lean/Migrated/' >/dev/null
git -C "$repo" checkout --quiet "$sha"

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
test "$(git get-tar-commit-id < "$output/source.tar")" = "$sha"
install -m 644 "$checker" "$output/check-site.sh"
