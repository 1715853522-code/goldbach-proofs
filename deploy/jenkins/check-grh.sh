#!/usr/bin/env bash
set -euo pipefail

cd "${GOLDBACH_GRH_PROJECT:-$(dirname "$0")/../../lean}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build checklemma +CheckerSuite.GRHConsumer
lake env .lake/build/bin/checklemma CheckerSuite.GRHConsumer CheckerSuite/GRHConsumer.statement check
