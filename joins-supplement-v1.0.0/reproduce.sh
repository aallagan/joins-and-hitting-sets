#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
${CC:-cc} -std=c99 -O2 -Wall -Wextra -o "$work/join_enum" join_enum.c
"$work/join_enum" all > "$work/join_enum_all.txt"
python3 verify_constructions.py > "$work/verify_constructions.txt"
diff -u logs/join_enum_all.txt "$work/join_enum_all.txt"
diff -u logs/verify_constructions.txt "$work/verify_constructions.txt"
printf '%s\n' 'All archived computational outputs reproduced.'
