"""Materialize the exact source plus an explicit live-input harness on stdout."""

import sys

from report import inventory, program


if __name__ == '__main__':
    inventory()
    sys.stdout.buffer.write(program())
