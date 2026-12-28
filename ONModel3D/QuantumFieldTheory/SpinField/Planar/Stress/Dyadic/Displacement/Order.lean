module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Gradient

/-!
# Arbitrary fixed-order lattice differences
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

def differences : List (Fin 3) → Observable → Observable
  | [], X => X
  | i :: I, X => incr (step i) (differences I X)

theorem InBox.differences (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν)
    (I : List (Fin 3)) : InBox ν (r + I.length) (differences I X) := by
  induction I with
  | nil => exact hX
  | cons i I ih =>
    rw [Displacement.differences, List.length_cons, ← add_assoc]
    exact ih.difference hν i

/-- Allocate the same number of heat steps to each forward difference. -/
theorem differences_le (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (I : List (Fin 3)) {h d : ℕ} (hr : r ≤ h) (hd : 0 < d) (hs : h + d * I.length ≤ s) :
    mirror ν (differences I X) s ≤ (stepCost / d)^I.length * mirror ν X h := by
  induction I generalizing s with
  | nil =>
    simp only [differences, List.length_nil, pow_zero, one_mul]
    exact mirror_antitone hν hX hr (by simpa using hs)
  | cons i I ih =>
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, ← add_assoc] at hs
    let t := h + d * I.length
    have hts : t+d ≤ s := hs
    have hr' : r + I.length ≤ t :=
      Nat.add_le_add hr (Nat.le_mul_of_pos_left _ hd)
    rw [differences, List.length_cons, pow_succ', mul_assoc]
    have hK := stepCost_pos
    have hg := gradient hν (hX.differences hν I) hr' (by omega : t < s) i
    exact hg.trans (mul_le_mul (div_le_div_of_nonneg_left hK.le
      (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr (by omega))) (ih (s := t) le_rfl)
      (mirror_nonneg ..) (by positivity))

/-- Explicit dependence on the order k, with a margin of at least k
between the inner and the outer mirrors. -/
theorem differences_half (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (I : List (Fin 3)) (hr : r ≤ s/2) (hI : I.length ≤ s - s/2) :
    mirror ν (differences I X) s ≤
      (4 * stepCost * I.length / s)^I.length * mirror ν X (s/2) := by
  by_cases h : I.length = 0
  · rw [List.length_eq_zero_iff.mp h]
    simp only [differences, List.length_nil, pow_zero, one_mul]
    exact mirror_antitone hν hX hr (by omega)
  let d := (s - s/2) / I.length
  have hp : 0 < I.length := Nat.pos_of_ne_zero h
  have hd : 0 < d := Nat.div_pos hI hp
  have hds : s / 2 + d * I.length ≤ s := by
    have := Nat.div_mul_le_self (s - s/2) I.length
    dsimp [d]
    omega
  have hl : s ≤ 4 * I.length * d := by
    let p := s - s/2
    have hup : p < I.length * (d+1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hm := Nat.add_lt_add_right (Nat.mod_lt p hp) (I.length*d)
      exact (Nat.mod_add_div p I.length).symm.trans_lt hm
    have hh := Nat.mul_le_mul_left I.length (show d + 1 ≤ 2*d by omega)
    have hu : p ≤ 2 * (I.length * d) := (hup.le.trans hh).trans_eq (by ring)
    rw [Nat.mul_assoc]
    dsimp [p] at hu
    omega
  have hK := stepCost_pos
  refine (differences_le hν hX I hr hd hds).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (mirror_nonneg ..))
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < s by omega))]
  have hb : (s : ℝ) ≤ 4 * (I.length : ℝ) * d := by exact_mod_cast hl
  exact (mul_le_mul_of_nonneg_left hb hK.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
