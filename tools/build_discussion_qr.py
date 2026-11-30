#!/usr/bin/env python3
"""Generate deploy/discussion-qr.svg, the QQ discussion-group invite code, as a vector graphic.

The invite code is data, not a picture: this script encodes the group invite URL into a QR
matrix (byte mode, error-correction level H) and writes it as a single-path SVG, so the site
serves a crisp vector code at any size instead of a screenshot PNG.

Usage:
    python3 tools/build_discussion_qr.py            # rewrite deploy/discussion-qr.svg
    python3 tools/build_discussion_qr.py --check    # verify the committed file is up to date

When the group changes, decode the new invite code (for example `zbarimg --raw <image>`), set
PAYLOAD and GROUP below, rerun this script, and update `qq_discussion_copy` in deploy/server.py.
"""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_FILE = ROOT / "deploy" / "discussion-qr.svg"

PAYLOAD = "https://qm.qq.com/q/eAQDwyyGmQ"
GROUP = "702562546"
LEVEL = "H"

# Error-correction level -> format-information bits.
EC_BITS = {"L": 1, "M": 0, "Q": 3, "H": 2}

# version -> level -> (EC codewords per block, [(block count, data codewords), ...])
BLOCKS = {
    1: {"L": (7, [(1, 19)]), "M": (10, [(1, 16)]), "Q": (13, [(1, 13)]), "H": (17, [(1, 9)])},
    2: {"L": (10, [(1, 34)]), "M": (16, [(1, 28)]), "Q": (22, [(1, 22)]), "H": (28, [(1, 16)])},
    3: {"L": (15, [(1, 55)]), "M": (26, [(1, 44)]), "Q": (18, [(2, 17)]), "H": (22, [(2, 13)])},
    4: {"L": (20, [(1, 80)]), "M": (18, [(2, 32)]), "Q": (26, [(2, 24)]), "H": (16, [(4, 9)])},
    5: {"L": (26, [(1, 108)]), "M": (24, [(2, 43)]), "Q": (18, [(2, 15), (2, 16)]), "H": (22, [(2, 11), (2, 12)])},
    6: {"L": (18, [(2, 68)]), "M": (16, [(4, 27)]), "Q": (24, [(4, 19)]), "H": (28, [(4, 15)])},
    7: {"L": (20, [(2, 78)]), "M": (18, [(4, 31)]), "Q": (18, [(2, 14), (4, 15)]), "H": (26, [(4, 13), (1, 14)])},
    8: {"L": (24, [(2, 97)]), "M": (22, [(2, 38), (2, 39)]), "Q": (22, [(4, 18), (2, 19)]), "H": (26, [(4, 14), (2, 15)])},
    9: {"L": (30, [(2, 116)]), "M": (22, [(3, 36), (2, 37)]), "Q": (20, [(4, 16), (4, 17)]), "H": (24, [(4, 12), (4, 13)])},
    10: {"L": (18, [(2, 68), (2, 69)]), "M": (26, [(4, 43), (1, 44)]), "Q": (24, [(6, 19), (2, 20)]), "H": (28, [(6, 15), (2, 16)])},
}

ALIGNMENT = {
    1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30],
    6: [6, 34], 7: [6, 22, 38], 8: [6, 24, 42], 9: [6, 26, 46], 10: [6, 28, 50],
}

MASKS = (
    lambda x, y: (x + y) % 2 == 0,
    lambda x, y: y % 2 == 0,
    lambda x, y: x % 3 == 0,
    lambda x, y: (x + y) % 3 == 0,
    lambda x, y: (y // 2 + x // 3) % 2 == 0,
    lambda x, y: x * y % 2 + x * y % 3 == 0,
    lambda x, y: (x * y % 2 + x * y % 3) % 2 == 0,
    lambda x, y: ((x + y) % 2 + x * y % 3) % 2 == 0,
)


def _gf_tables():
    exp, log = [0] * 512, [0] * 256
    value = 1
    for i in range(255):
        exp[i] = value
        log[value] = i
        value <<= 1
        if value & 0x100:
            value ^= 0x11D
    for i in range(255, 512):
        exp[i] = exp[i - 255]
    return exp, log


EXP, LOG = _gf_tables()


def _gf_mul(a, b):
    return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]


def _generator(degree):
    """Reed-Solomon generator polynomial, highest degree first."""
    poly = [1]
    for i in range(degree):
        grown = [0] * (len(poly) + 1)
        for j, coefficient in enumerate(poly):
            grown[j] ^= coefficient
            grown[j + 1] ^= _gf_mul(coefficient, EXP[i])
        poly = grown
    return poly


def _ec_codewords(data, degree):
    generator = _generator(degree)
    remainder = [0] * degree
    for byte in data:
        factor = byte ^ remainder[0]
        remainder = remainder[1:] + [0]
        for j in range(degree):
            remainder[j] ^= _gf_mul(generator[j + 1], factor)
    return remainder


def _data_codewords(version, level):
    return sum(count * size for count, size in BLOCKS[version][level][1])


def _capacity(version, level):
    return (_data_codewords(version, level) * 8 - 12) // 8  # byte mode, versions 1-10


def _codewords(payload, version, level):
    ec_length, groups = BLOCKS[version][level]
    capacity = _data_codewords(version, level)
    bits = []

    def push(value, length):
        bits.extend((value >> i) & 1 for i in range(length - 1, -1, -1))

    push(0b0100, 4)  # byte mode
    push(len(payload), 8)
    for byte in payload:
        push(byte, 8)
    push(0, min(4, capacity * 8 - len(bits)))  # terminator
    bits.extend([0] * (-len(bits) % 8))
    data = [int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8)]
    start = len(data)
    for i in range(start, capacity):
        data.append(0xEC if (i - start) % 2 == 0 else 0x11)

    blocks, ec_blocks = [], []
    position = 0
    for count, size in groups:
        for _ in range(count):
            block = data[position:position + size]
            position += size
            blocks.append(block)
            ec_blocks.append(_ec_codewords(block, ec_length))

    interleaved = []
    for i in range(max(len(block) for block in blocks)):
        interleaved.extend(block[i] for block in blocks if i < len(block))
    for i in range(ec_length):
        interleaved.extend(block[i] for block in ec_blocks)
    return interleaved


def _bch(value, generator, shift):
    remainder = value << shift
    for i in range(shift - 1, -1, -1):
        if remainder >> (i + shift) & 1:
            remainder ^= generator << i
    return remainder


def _penalty(modules, size):
    score = 0
    lines = modules + [[modules[y][x] for y in range(size)] for x in range(size)]
    for line in lines:
        run_colour, run_length = line[0], 1
        for cell in line[1:]:
            if cell == run_colour:
                run_length += 1
            else:
                if run_length >= 5:
                    score += 3 + run_length - 5
                run_colour, run_length = cell, 1
        if run_length >= 5:
            score += 3 + run_length - 5
        text = "".join("1" if cell else "0" for cell in line)
        score += 40 * (text.count("10111010000") + text.count("00001011101"))
    for y in range(size - 1):
        for x in range(size - 1):
            if modules[y][x] == modules[y][x + 1] == modules[y + 1][x] == modules[y + 1][x + 1]:
                score += 3
    dark = sum(sum(1 for cell in row if cell) for row in modules)
    score += (abs(dark * 20 - size * size * 10) // (size * size)) * 10
    return score


def _matrix(payload, version, level):
    size = version * 4 + 17
    modules = [[False] * size for _ in range(size)]
    function = [[False] * size for _ in range(size)]

    def set_function(x, y, dark):
        modules[y][x] = dark
        function[y][x] = True

    for i in range(size):
        set_function(6, i, i % 2 == 0)
        set_function(i, 6, i % 2 == 0)
    for cx, cy in ((3, 3), (size - 4, 3), (3, size - 4)):
        for dy in range(-4, 5):
            for dx in range(-4, 5):
                x, y = cx + dx, cy + dy
                if 0 <= x < size and 0 <= y < size:
                    set_function(x, y, max(abs(dx), abs(dy)) not in (2, 4))
    centres = ALIGNMENT[version]
    last = len(centres) - 1
    for i, cx in enumerate(centres):
        for j, cy in enumerate(centres):
            if (i, j) in ((0, 0), (0, last), (last, 0)):
                continue
            for dy in range(-2, 3):
                for dx in range(-2, 3):
                    set_function(cx + dx, cy + dy, max(abs(dx), abs(dy)) != 1)

    if version >= 7:
        bits = (version << 12) | _bch(version, 0x1F25, 12)
        for i in range(18):
            a, b = size - 11 + i % 3, i // 3
            set_function(a, b, bool(bits >> i & 1))
            set_function(b, a, bool(bits >> i & 1))

    def draw_format(mask):
        data = (EC_BITS[level] << 3) | mask
        bits = ((data << 10) | _bch(data, 0x537, 10)) ^ 0x5412
        for i in range(6):
            set_function(8, i, bool(bits >> i & 1))
        set_function(8, 7, bool(bits >> 6 & 1))
        set_function(8, 8, bool(bits >> 7 & 1))
        set_function(7, 8, bool(bits >> 8 & 1))
        for i in range(9, 15):
            set_function(14 - i, 8, bool(bits >> i & 1))
        for i in range(8):
            set_function(size - 1 - i, 8, bool(bits >> i & 1))
        for i in range(8, 15):
            set_function(8, size - 15 + i, bool(bits >> i & 1))
        set_function(8, size - 8, True)

    draw_format(0)  # reserve the format-information modules

    stream = []
    for codeword in _codewords(payload, version, level):
        stream.extend((codeword >> i) & 1 for i in range(7, -1, -1))
    column, upward, index = size - 1, True, 0
    while column > 0:
        if column == 6:
            column = 5
        for step in range(size):
            y = size - 1 - step if upward else step
            for x in (column, column - 1):
                if not function[y][x] and index < len(stream):
                    modules[y][x] = bool(stream[index])
                    index += 1
        upward = not upward
        column -= 2
    if index != len(stream):
        raise SystemExit(f"placed {index} of {len(stream)} data bits")

    def apply_mask(mask):
        for y in range(size):
            for x in range(size):
                if not function[y][x] and MASKS[mask](x, y):
                    modules[y][x] = not modules[y][x]

    best, best_score = None, None
    for mask in range(8):
        apply_mask(mask)
        draw_format(mask)
        score = _penalty(modules, size)
        if best_score is None or score < best_score:
            best, best_score = mask, score
        apply_mask(mask)  # undo; format bits are redrawn on the next round
    apply_mask(best)
    draw_format(best)
    return modules


def render_svg(modules, payload, group, quiet=4, dark="#111111"):
    size = len(modules)
    span = size + quiet * 2
    parts = []
    for y, row in enumerate(modules):
        x = 0
        while x < size:
            if row[x]:
                start = x
                while x < size and row[x]:
                    x += 1
                parts.append(f"M{start + quiet} {y + quiet}h{x - start}v1h-{x - start}z")
            else:
                x += 1
    return (
        "<!-- QQ discussion-group invite code, generated by tools/build_discussion_qr.py."
        f" Group {group}. Payload: {payload} -->\n"
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {span} {span}"'
        f' width="{span * 4}" height="{span * 4}" shape-rendering="crispEdges">\n'
        f'  <rect width="{span}" height="{span}" fill="#ffffff"/>\n'
        f'  <path fill="{dark}" d="{"".join(parts)}"/>\n'
        "</svg>\n"
    )


def build(payload=PAYLOAD, group=GROUP, level=LEVEL):
    data = payload.encode("utf-8")
    version = next((v for v in sorted(BLOCKS) if len(data) <= _capacity(v, level)), None)
    if version is None:
        raise SystemExit(f"payload of {len(data)} bytes does not fit a supported QR version")
    return render_svg(_matrix(data, version, level), payload, group)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="verify deploy/discussion-qr.svg is current")
    parser.add_argument("--payload", default=PAYLOAD, help="invite URL encoded in the QR code")
    parser.add_argument("--group", default=GROUP, help="group number recorded in the SVG comment")
    parser.add_argument("--out", type=Path, default=OUT_FILE, help="output SVG path")
    args = parser.parse_args()

    content = build(args.payload, args.group)
    if args.check:
        current = args.out.read_text(encoding="utf-8") if args.out.exists() else ""
        if current != content:
            raise SystemExit(f"{args.out} is out of date; run `python3 tools/build_discussion_qr.py`.")
        print(f"{args.out} is up to date")
        return
    args.out.write_text(content, encoding="utf-8")
    print(f"wrote {args.out} ({len(content)} bytes)")


if __name__ == "__main__":
    sys.exit(main())
