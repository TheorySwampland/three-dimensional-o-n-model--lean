module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative

/-! Convert the strict box powers into the corresponding axial powers
with the same exponent margin and the same pair of constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r : ℝ}

theorem regular_of_relative (hν : IsFreeBoundaryState betaChi ν) {L z : ℝ} (hL : 0 < L)
    (hl : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
      L * ((N : ℝ) / n) ^ z ≤ boxSum ν N / boxSum ν n) (N : ℕ) :
    Charge.Regular (boxSum ν) z L⁻¹ N := by
  intro n hn hN
  have h := hl n N hn hN
  have h₁ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₂ : 0 < (N : ℝ) := Nat.cast_pos.mpr (hn.trans hN)
  have h₃ := boxSum_pos hν n
  have h₄ : 0 < ((N : ℝ) / n) ^ z := by positivity
  rw [← inv_div, Real.inv_rpow (div_pos h₂ h₁).le]
  field_simp at h ⊢
  linarith only [h]

theorem powers_of_fixed_dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hd : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      1 / 2 < dimension p μ ∧ dimension p μ < 3 / 4) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ 0 < c ∧ 0 < C ∧
      ∀ n N : ℕ, 1 ≤ n → n ≤ N →
        c * ((N : ℝ) / n) ^ (3 / 2 + η) ≤ boxSum ν N / boxSum ν n ∧
        boxSum ν N / boxSum ν n ≤ C * ((N : ℝ) / n) ^ (2 - η) ∧
        c * ((N : ℝ) / n) ^ (1 + η) * axial ν N ≤ axial ν n ∧
        axial ν n ≤ C * ((N : ℝ) / n) ^ (3 / 2 - η) * axial ν N := by
  obtain ⟨η, L, U, hη, hη', hL, hU, hb⟩ := (strict_dimension_iff hν hS hp hi hu a).mp hd
  have hl := regular_of_relative hν (z := 3 / 2 + η) hL fun n N hn hN => (hb n N hn hN).1
  obtain ⟨l, u, h₁, h₂, ha⟩ := Record.Axis.axial_powers hν (q := 2 - η)
    (by linarith : 1 ≤ 3 / 2 + η) (inv_pos.mpr hL) hU hl fun n N hn hN => (hb n N hn hN).2
  rw [show 3 - (2 - η) = 1 + η by ring, show 3 - (3 / 2 + η) = 3 / 2 - η by ring] at ha
  refine ⟨η, min L l, max U u, hη, hη', by positivity, by positivity, fun n N hn hN => ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (hn.trans hN)
  obtain ⟨h₃, h₄⟩ := hb n N hn hN
  obtain ⟨h₅, h₆⟩ := ha n N hn hN
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h₃,
    h₄.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      (axial_nonneg hν N)).trans h₅,
    h₆.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (axial_nonneg hν N))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
