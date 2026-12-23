"""Planar HR 8799 model inspired by Table 1, Goździewski & Migaszewski (2020).

Parameters are fixed decimals. We use IAU nominal conversion constants and
no astrometric projection. These choices define a comparison problem.
"""
from pathlib import Path
from fractions import Fraction as R
import sys
HERE=Path(__file__).resolve().parent
BASE=HERE.parents[1]
sys.path.insert(0,str(BASE/'src'))
from model import AU,YEAR

PLANETS='edcb'
MASS=['7.34688506','8.97059370','7.78986828','5.85290522']
AXIS=['16.21068245','26.59727940','41.27484337','71.42244964']
ECC=['0.14421803','0.11377309','0.05273512','0.01587597']
ARG=['111.05649395','28.35795849','92.75709369','41.35621703']
ANOM=['-23.88996589','60.75229572','144.93313134','-47.73005711']
SOLAR=R('1.3271244e11')
JOVIAN=R('1.2668653e8')
STAR=R('1.52')
MU=[z*YEAR**2/AU**3 for z in [STAR*SOLAR,*[R(x)*JOVIAN for x in MASS]]]
C=[x/MU[0] for x in MU[1:]]
UNIT=R('5.50607305577')
LENGTH=36
KAPPA=MU[0]*UNIT**2/LENGTH**3
I=1<<160
F=1<<96
ROWS=[i for i in range(16) if i not in (8,15)]
COLS=[i for i in range(17) if i not in (0,4,7)]
