#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe cache get
lake build Challenge Solution Axioms
lake comparator
