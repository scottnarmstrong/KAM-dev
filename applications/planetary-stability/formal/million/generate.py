"""Source and output locations of the specialized ten-body evaluator."""
from pathlib import Path
HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent
OUT = FORMAL / "build/million"
