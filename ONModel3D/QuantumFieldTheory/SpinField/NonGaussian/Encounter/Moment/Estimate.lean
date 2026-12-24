module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Moment.Count

/-! Second moment and Cauchy–Schwarz in the normalization of the
original magnetic window. All child cubes read from the same positive
functional restricted to the same-sign connection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {R m L : ℕ}
  {W : (Sample → ℝ) →ₗ[ℝ] ℝ} {ε C A B : ℝ}

structure Upper (ν : ProbabilityMeasure (SpinConfiguration 2))
    (R m : ℕ) (A B : ℝ) (W : (Sample → ℝ) →ₗ[ℝ] ℝ) : Prop where
  mono : Monotone W
  point : ∀ x ∈ box R, W (visit x) ≤ A * Dipole.harmonic ν R
  ordered : ∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ t : Fin m → Site, (∀ i, t i ∈ box R) →
    W (chain l t) ≤ B * Dipole.harmonic ν (radius l)^m *
      (Dipole.magnetic ν (radius l)/Dipole.magnetic ν R)^2

def factor (m L : ℕ) (A B C : ℝ) :=
  momentConstant m L (max A (B*scaleCost m L)) C

theorem factor_pos (hc : ScaleChoice ε m L) (hC : 1 ≤ C)
    (ha : 0 < A) (B : ℝ) : 0 < factor m L A B C :=
  momentConstant_pos m hc.two (ha.trans_le (le_max_left _ _)) hC

theorem Upper.second (hu : Upper ν R m A B W)
    (hν : IsFreeBoundaryState β ν) (hc : ScaleChoice ε m L)
    (hC : 1 ≤ C) (ha : 0 < A) (hb : 0 < B) (hR : 1 ≤ R)
    (hr : Charge.Regular (Charge.mass ν) ε C R) :
    W (fun s => count (box R) s ^ 2) ≤ factor m L A B C * Charge.mass ν R ^ 2 := by
  let K := max A (B * scaleCost m L)
  have hk : 0 < K := ha.trans_le (le_max_left _ _)
  have hv (t : ℕ) := volumeScale_bounds (r := t) hc.positive hC (Charge.one_le_mass hν) hr
  refine second_moment (V := volumeScale (Charge.mass ν) ε C R)
    hc.three hc.two hR (Charge.mass_pos hν _) hk hC hu.mono
    hv (fun l _ _ => hc.contract hC (Charge.one_le_mass hν) l) ?_ ?_
  · intro o r _ _
    exact count_cube_le hν hR hk (fun x hx => (hu.point x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Dipole.harmonic_pos hν _).le)) o r
  · intro o l hl ht
    have hlR := (Nat.le_mul_of_pos_left l (by have := hc.two; omega : 0 < L)).trans ht
    have hv' := zero_le_one.trans (hv (L*l) (Nat.mul_pos (by have := hc.two; omega) hl) ht).1
    have hm := Charge.mass_pos hν R
    refine (tuples_cube_le hν hc hC hr hb hl ht (hu.ordered l hl hlR) o).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hm.le) (pow_nonneg hv' _)

/-- Scalar Cauchy–Schwarz for an upper estimate of the second moment.
Using the positive bound avoids dividing by the mass of the event. -/
theorem first_sq_le (hw : Monotone W) {F : Sample → ℝ} {M : ℝ}
    (hm : 0 < M) (hs : W (fun s => F s ^ 2) ≤ M) : W F ^ 2 ≤ M * W 1 := by
  have hp : (2 * M * W F) • F ≤
      M^2 • (1 : Sample → ℝ) + (W F)^2 • (fun s => F s ^ 2) := by
    intro s
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.one_apply,mul_one]
    linarith only [sq_nonneg (M - W F * F s)]
  have ht := hw hp
  simp only [map_add, map_smul, smul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht, mul_le_mul_of_nonneg_left hs (sq_nonneg (W F))]

theorem Upper.first (hu : Upper ν R m A B W)
    (hν : IsFreeBoundaryState β ν) (hc : ScaleChoice ε m L)
    (hC : 1 ≤ C) (ha : 0 < A) (hb : 0 < B) (hR : 1 ≤ R)
    (hr : Charge.Regular (Charge.mass ν) ε C R) :
    (W (count (box R)) / Charge.mass ν R)^2 ≤ factor m L A B C * W 1 := by
  have hf := factor_pos hc hC ha B
  have hp := Charge.mass_pos hν R
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact (first_sq_le hu.mono (by positivity) (hu.second hν hc hC ha hb hR hr)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
