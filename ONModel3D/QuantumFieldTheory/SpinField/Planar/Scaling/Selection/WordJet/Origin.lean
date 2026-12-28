module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Exchange
import Mathlib.Tactic.Ring

/-! Exact identifications of the two coefficient readings and their
zero-order specialization. The record weights enter once in each word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

/-- Forget the test direction while preserving all original degrees. -/
def Pair.origin (v : Pair) : Leg where
  d := PowerSeries.map constantCoeff v.d
  u := PowerSeries.map constantCoeff v.u
  f := PowerSeries.map constantCoeff v.f
  D := constantCoeff v.D
  U := constantCoeff v.U
  F := constantCoeff v.F
  marginal := by rw [coeff_map, v.marginal, map_one]
  root := by rw [coeff_map, v.reference, map_one]
  branch := by rw [← coeff_zero_eq_constantCoeff_apply]; exact v.branch

namespace Change

variable (t : Change)

def origin : Table where
  Ω := t.Ω
  I := t.I
  atoms := t.atoms
  legs := t.legs
  p := t.p
  q := t.q
  density x := PowerSeries.map constantCoeff (t.Q x)
  leg x i := (t.pair x i).origin
  p_nonneg := t.hp
  q_nonneg := t.hq
  normalized x hx := by rw [coeff_map, t.q_unit x hx, map_one]

def atSource : Shift :=
  ∑ x ∈ t.atoms, C (C (t.q x)) * (t.Q x * ∏ i ∈ t.legs, (t.pair x i).f)

def atTarget : Direction :=
  ∑ x ∈ t.atoms, C (t.p x) * (t.P x * ∏ i ∈ t.legs, (t.pair x i).F)

theorem actual_eq (k : ℕ) : t.actual k = coeff k t.atTarget := by
  simp only [actual, atTarget, map_sum, coeff_C_mul]

theorem translated_eq (m k : ℕ) : t.translated m k = coeff k (read m t.atSource) := by
  simp only [translated, atSource, read, map_sum, coeff_C_mul, mul_sum]
  exact sum_comm

theorem actual_zero : t.actual 0 = t.origin.prediction := by
  unfold actual Table.prediction
  refine sum_congr rfl fun x hx => ?_
  have h := t.p_unit x hx
  rw [coeff_zero_eq_constantCoeff_apply] at h
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_prod, h, one_mul]
  rfl

theorem translated_zero (m : ℕ) :
    t.translated m 0 = ∑ j ∈ range (m+1), t.origin.term j := by
  unfold translated
  rw [Table.term_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_insertNone, coeff_zero_eq_constantCoeff_apply, read, read, map_sum]
  congr 1
  change (∑ j ∈ range (m+1), constantCoeff (coeff j (t.Q x * ∏ i ∈ t.legs, (t.pair x i).f))) =
    ∑ j ∈ range (m+1), coeff j (PowerSeries.map constantCoeff (t.Q x) *
      ∏ i ∈ t.legs, PowerSeries.map constantCoeff (t.pair x i).f)
  simp only [← map_prod, ← map_mul, coeff_map]

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
