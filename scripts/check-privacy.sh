#!/bin/sh
# Looks for owner-specific details and secrets in the tracked text files and images, and, with a commit range
# (sh scripts/check-privacy.sh BASE..HEAD), in that range's commit messages; it also lists the binary files the
# range adds or changes, which no pattern can read, for a look by hand. Keep matched text out of CI logs.
set -eu

cd "$(git rev-parse --show-toplevel)"
range="${1:-}"

# The owner's addresses, home paths (also Windows), host and e-mail names, PEM private keys, GitHub tokens, MAC
# addresses, private (RFC 1918) addresses, and serial-like values under a serial key. The [x] brackets keep this file
# from matching itself.
pattern='(^|[^0-9.])10[.]25[.]([0-9]{1,3}[.][0-9]{1,3}([^0-9.]|$)|[^0-9]|$)|/[U]sers/[[:alnum:]_.-]+|/[h]ome/[[:alnum:]_][[:alnum:]_.-]*/|(^|[^[:alnum:]])[c]ortexos([^[:alnum:]]|$)|[[:alnum:]_.%+-]*([h]eitor|[m]orsch|[i]ngrid)[[:alnum:]_.%+-]*@[[:alnum:].-]+[.][[:alpha:]]{2,}'
pattern="$pattern"'|[A-Za-z]:[\/]+[U]sers[\/]+[[:alnum:]_.<>-]+|-----[B]EGIN [A-Z ]*PRIVATE KEY-----|(^|[^[:alnum:]_])[g]h[pousr]_[[:alnum:]]{20,}|(^|[^[:xdigit:]:-])([[:xdigit:]]{2}[:-]){5}[[:xdigit:]]{2}([^[:xdigit:]:-]|$)'
pattern="$pattern"'|(^|[^0-9.])(1[0]([.][0-9]{1,3}){3}|19[2][.]168([.][0-9]{1,3}){2}|17[2][.](1[6-9]|2[0-9]|3[01])([.][0-9]{1,3}){2})([^0-9.]|$)'
pattern="$pattern"'|["'"'"']?([s]n|[s]erial|[s]erial_number|[d]ev_id|[d]evice_id)["'"'"']?[[:space:]]*[:=][[:space:]]*["'"'"']?[A-Z0-9]{12,}'
# What those patterns also find that is a placeholder, not a leak: the Spoolman container's fixed mount, the
# documented example networks (10.0.0.0/24, 192.168.1.0/24 and two more example addresses), placeholder Windows
# user names, serials that say they are test values.
allowed='^/home/app/$|^[^0-9]?(10[.]0[.]0|192[.]168[.]1)[.][0-9]{1,3}[^0-9.]?$|^[^0-9]?10[.](1[.]2[.]3|9[.]9[.]9)[^0-9.]?$|[\/][U]sers[\/]+(a|someone[.]long|<name>)$|TEST|EXAMPLE|^[^A-Z0-9]*[A-Za-z_"'"'"']*[[:space:]]*[:=][[:space:]]*["'"'"']?0+$'
# JWT-like bearer tokens (case-sensitive).
jwt='[e]yJ[A-Za-z0-9_-]{20,}[.]'

fail() { echo "Privacy check failed ($1). Replace owner-specific details with placeholders." >&2; exit 1; }

# found LABEL STATUS MATCHES: grep's status (0 found, 1 none, other: error) and what it found; placeholders don't count.
found() {
  case "$2" in
    0) if printf '%s\n' "$3" | grep -Eiv -e "$allowed" >/dev/null; then fail "$1"; fi ;;
    1) ;;
    *) exit "$2" ;;
  esac
}

status=0
matches=$(git grep -IohEi -e "$pattern" -- .) || status=$?
found "tracked files" "$status" "$matches"
status=0
matches=$(git grep -IohE -e "$jwt" -- .) || status=$?
found "token in tracked files" "$status" "$matches"

# Text chunks in the tracked images (PNG tEXt/zTXt/iTXt/eXIf, WebP EXIF/XMP): a screenshot can carry a host name,
# a path or a camera's metadata. Images are written without them (scripts/store_images).
status=0
git ls-files -z -- '*.png' '*.webp' | python3 -c '
import struct, sys
bad = []
for name in filter(None, sys.stdin.buffer.read().split(b"\0")):
    data = open(name, "rb").read()
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        i = 8
        while i + 8 <= len(data):
            size, kind = struct.unpack(">I4s", data[i:i + 8])
            if kind in (b"tEXt", b"zTXt", b"iTXt", b"eXIf"):
                bad.append(name.decode())
                break
            i += 12 + size
    elif data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        i = 12
        while i + 8 <= len(data):
            kind, size = data[i:i + 4], struct.unpack("<I", data[i + 4:i + 8])[0]
            if kind in (b"EXIF", b"XMP "):
                bad.append(name.decode())
                break
            i += 8 + size + (size & 1)
print("\n".join(bad))
sys.exit(1 if bad else 0)
' >/dev/null || status=$?
[ "$status" = 0 ] || fail "metadata in tracked images"

if [ -n "$range" ]; then
  status=0
  matches=$(git log --format=%B "$range" | grep -oEi -e "$pattern") || status=$?
  found "commit messages" "$status" "$matches"
  status=0
  matches=$(git log --format=%B "$range" | grep -oE -e "$jwt") || status=$?
  found "token in commit messages" "$status" "$matches"
  binaries=$(git diff --numstat --diff-filter=AM "$range" | awk -F '\t' '$1 == "-" { print $3 }')
  if [ -n "$binaries" ]; then
    echo "Binary files this range adds or changes; check them by hand (screenshots, serials, addresses):"
    printf '%s\n' "$binaries"
  fi
fi
