"""Compatibility entry point for the controls now in tests/check_grid.py."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tests.check_grid import check_case, controls, main, realized


if __name__ == "__main__":
    main()
