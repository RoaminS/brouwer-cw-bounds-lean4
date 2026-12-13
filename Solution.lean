module
public import ConstantWeight.Certs0
public import ConstantWeight.Certs1
public import ConstantWeight.Certs2
public import ConstantWeight.Certs3
/- Copyright 2026 Romain Kocupyr.
Licensed under the Apache License, Version 2.0. -/
@[expose] public section

open Finset

theorem cw_26_6_13_J : Upper 26 6 13 61120 := by
  exact johnson (n := 25) (w := 12) (B := 30560) cw_25_6_12

theorem cw_30_12_12_J : Upper 30 12 12 490 := by
  exact johnson (n := 29) (w := 11) (B := 196) cw_29_12_11

theorem cw_32_12_11_J : Upper 32 12 11 564 := by
  exact johnson (n := 31) (w := 10) (B := 194) cw_31_12_10
