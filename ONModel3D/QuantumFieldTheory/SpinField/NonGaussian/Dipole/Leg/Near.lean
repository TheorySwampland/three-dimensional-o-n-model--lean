module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Scale.Window

/-! One fixed magnetic leg, with an arbitrary subset of the averaging
window on the near side of the mirror. The normalization is the one
in the charge criterion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem magnetic_axis (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ l R : ℕ, 0 < l → l ≤ R → R ≤ M*l →
      Threshold.axial ν l ≤ A * magnetic ν R := by
  obtain ⟨N,hN⟩ := exists_nat_gt (27 * Critical.pointDecayConstant * (M:ℝ)^3)
  have hp := Critical.pointDecayConstant_pos
  refine ⟨N,lt_of_le_of_lt (by positivity) hN,fun l R hl hr hm => ?_⟩
  exact Charge.magnetic_upper_of_coordinate hν hl hr hm hN.le
    (z := Pi.single 0 (l:ℤ)) (by simp)

theorem reflected_scale (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l R : ℕ, 0 < l → l ≤ R → R ≤ M*l →
      Reflection.squareBound ν l ≤ C * Charge.variance ν R * harmonic ν R := by
  obtain ⟨A,hA,hv⟩ := variance_seven hν
  obtain ⟨B,hB,hh⟩ := harmonic_le_mul hν M
  have hm := Macro.averageConstant_pos
  refine ⟨Macro.averageConstant*A*B, by positivity, fun l R hl hr hd => ?_⟩
  have hp := Charge.variance_pos hν R
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hv R (hl.trans_le hr) l hr) hm.le)
    (hh l R hl hr hd) (harmonic_pos hν l).le (by positivity)).trans_eq (by ring)

theorem near_leg (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l R : ℕ, 0 < l → l ≤ R → R ≤ M*l →
      ∀ (x y : Site) (i : Fin 3), l ≤ (y i-x i).natAbs →
      ∀ D : Finset Site, (∀ u ∈ D, u-x ∈ box (l/2)) →
      Charge.weight ν R * (∑ u ∈ D, Bridge.fourPoint ν x x y u) ≤
        C * Real.sqrt (magnetic ν R) * Real.sqrt (harmonic ν R) := by
  obtain ⟨A,hA,ha⟩ := reflected_scale hν M
  obtain ⟨B,hB,hb⟩ := magnetic_axis hν M
  refine ⟨Real.sqrt (A*B),by positivity,fun l R hl hr hd x y i hxy D ht => ?_⟩
  have hv := Charge.variance_pos hν R
  have hh := harmonic_pos hν R
  have hm := magnetic_pos hν R
  have hs := Reflection.near_sq (x := x) (y := y) hν i hxy ht
  have hu := hs.trans (mul_le_mul (ha l R hl hr hd) (hb l R hl hr hd)
    (Threshold.twoPoint_nonneg hν _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Charge.weight_sq hν, inv_mul_eq_div, div_le_iff₀ hv, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hm.le, Real.sq_sqrt hh.le]
  exact hu.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
