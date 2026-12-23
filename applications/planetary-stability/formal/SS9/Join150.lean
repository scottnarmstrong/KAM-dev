/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.JoinFirst
public import SS9.JoinLast
public import SS9.JoinLater
public import SS9.JoinChange
public import SS9.JoinTotal

/-!
# A change of basis at year 150,000

The two integer matrix product tests control the coordinate change.
The rows come from the three checkpoint matrices and two approximate solutions.
-/

@[expose] public section
namespace SS9.Join.Later

def data : Transfer := ⟨first,last,later,change,total⟩

theorem rows0_1 : Verified data 0 1 :=
  .rows (n := 1) (by decide +kernel)

theorem rows1_3 : Verified data 1 3 :=
  .rows (n := 2) (by decide +kernel)

theorem rows0_3 : Verified data 0 3 :=
  .join rows0_1 rows1_3

theorem rows3_4 : Verified data 3 4 :=
  .rows (n := 1) (by decide +kernel)

theorem rows4_6 : Verified data 4 6 :=
  .rows (n := 2) (by decide +kernel)

theorem rows3_6 : Verified data 3 6 :=
  .join rows3_4 rows4_6

theorem rows0_6 : Verified data 0 6 :=
  .join rows0_3 rows3_6

theorem rows6_7 : Verified data 6 7 :=
  .rows (n := 1) (by decide +kernel)

theorem rows7_9 : Verified data 7 9 :=
  .rows (n := 2) (by decide +kernel)

theorem rows6_9 : Verified data 6 9 :=
  .join rows6_7 rows7_9

theorem rows9_11 : Verified data 9 11 :=
  .rows (n := 2) (by decide +kernel)

theorem rows11_13 : Verified data 11 13 :=
  .rows (n := 2) (by decide +kernel)

theorem rows9_13 : Verified data 9 13 :=
  .join rows9_11 rows11_13

theorem rows6_13 : Verified data 6 13 :=
  .join rows6_9 rows9_13

theorem rows0_13 : Verified data 0 13 :=
  .join rows0_6 rows6_13

theorem rows13_14 : Verified data 13 14 :=
  .rows (n := 1) (by decide +kernel)

theorem rows14_16 : Verified data 14 16 :=
  .rows (n := 2) (by decide +kernel)

theorem rows13_16 : Verified data 13 16 :=
  .join rows13_14 rows14_16

theorem rows16_18 : Verified data 16 18 :=
  .rows (n := 2) (by decide +kernel)

theorem rows18_20 : Verified data 18 20 :=
  .rows (n := 2) (by decide +kernel)

theorem rows16_20 : Verified data 16 20 :=
  .join rows16_18 rows18_20

theorem rows13_20 : Verified data 13 20 :=
  .join rows13_16 rows16_20

theorem rows20_21 : Verified data 20 21 :=
  .rows (n := 1) (by decide +kernel)

theorem rows21_23 : Verified data 21 23 :=
  .rows (n := 2) (by decide +kernel)

theorem rows20_23 : Verified data 20 23 :=
  .join rows20_21 rows21_23

theorem rows23_25 : Verified data 23 25 :=
  .rows (n := 2) (by decide +kernel)

theorem rows25_27 : Verified data 25 27 :=
  .rows (n := 2) (by decide +kernel)

theorem rows23_27 : Verified data 23 27 :=
  .join rows23_25 rows25_27

theorem rows20_27 : Verified data 20 27 :=
  .join rows20_23 rows23_27

theorem rows13_27 : Verified data 13 27 :=
  .join rows13_20 rows20_27

theorem rows0_27 : Verified data 0 27 :=
  .join rows0_13 rows13_27

theorem rows27_28 : Verified data 27 28 :=
  .rows (n := 1) (by decide +kernel)

theorem rows28_30 : Verified data 28 30 :=
  .rows (n := 2) (by decide +kernel)

theorem rows27_30 : Verified data 27 30 :=
  .join rows27_28 rows28_30

theorem rows30_31 : Verified data 30 31 :=
  .rows (n := 1) (by decide +kernel)

theorem rows31_33 : Verified data 31 33 :=
  .rows (n := 2) (by decide +kernel)

theorem rows30_33 : Verified data 30 33 :=
  .join rows30_31 rows31_33

theorem rows27_33 : Verified data 27 33 :=
  .join rows27_30 rows30_33

theorem rows33_34 : Verified data 33 34 :=
  .rows (n := 1) (by decide +kernel)

theorem rows34_36 : Verified data 34 36 :=
  .rows (n := 2) (by decide +kernel)

theorem rows33_36 : Verified data 33 36 :=
  .join rows33_34 rows34_36

theorem rows36_38 : Verified data 36 38 :=
  .rows (n := 2) (by decide +kernel)

theorem rows38_40 : Verified data 38 40 :=
  .rows (n := 2) (by decide +kernel)

theorem rows36_40 : Verified data 36 40 :=
  .join rows36_38 rows38_40

theorem rows33_40 : Verified data 33 40 :=
  .join rows33_36 rows36_40

theorem rows27_40 : Verified data 27 40 :=
  .join rows27_33 rows33_40

theorem rows40_41 : Verified data 40 41 :=
  .rows (n := 1) (by decide +kernel)

theorem rows41_43 : Verified data 41 43 :=
  .rows (n := 2) (by decide +kernel)

theorem rows40_43 : Verified data 40 43 :=
  .join rows40_41 rows41_43

theorem rows43_45 : Verified data 43 45 :=
  .rows (n := 2) (by decide +kernel)

theorem rows45_47 : Verified data 45 47 :=
  .rows (n := 2) (by decide +kernel)

theorem rows43_47 : Verified data 43 47 :=
  .join rows43_45 rows45_47

theorem rows40_47 : Verified data 40 47 :=
  .join rows40_43 rows43_47

theorem rows47_48 : Verified data 47 48 :=
  .rows (n := 1) (by decide +kernel)

theorem rows48_50 : Verified data 48 50 :=
  .rows (n := 2) (by decide +kernel)

theorem rows47_50 : Verified data 47 50 :=
  .join rows47_48 rows48_50

theorem rows50_52 : Verified data 50 52 :=
  .rows (n := 2) (by decide +kernel)

theorem rows52_54 : Verified data 52 54 :=
  .rows (n := 2) (by decide +kernel)

theorem rows50_54 : Verified data 50 54 :=
  .join rows50_52 rows52_54

theorem rows47_54 : Verified data 47 54 :=
  .join rows47_50 rows50_54

theorem rows40_54 : Verified data 40 54 :=
  .join rows40_47 rows47_54

theorem rows27_54 : Verified data 27 54 :=
  .join rows27_40 rows40_54

theorem data_verified : Verified data 0 54 :=
  .join rows0_27 rows27_54

end SS9.Join.Later
end
