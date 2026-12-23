"""Paths for the checked Kepler-47 specialization and its proposal tools."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
FORMAL=HERE.parent
OUT=FORMAL/'build/k47'
sys.path.insert(0,str(FORMAL.parent/'exoplanets/kepler47'))
from binary import check

def sub(s,old,new,n=1):
    check(s.count(old)==n,(old,n,s.count(old)))
    return s.replace(old,new)
