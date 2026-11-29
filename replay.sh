#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r f; do lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "${f%.lean}.olean" "$f"; done <order.txt
lean App.lean
