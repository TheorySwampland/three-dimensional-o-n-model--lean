module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Row

/-!
# Pairing a fixed magnetic point with a window

A width `R` contributes the unit at spacing `1/R`. The physical window
can have any radius between `a R` and one, and its center can be unrelated
to the marked sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open StatisticalMechanics.PhaseDiagram

namespace SmallWindow

/-- Two magnetic points normalized at their common separation scale. -/
theorem width_pair_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ+, ∀ x : Site, c * (R.val : ℝ) ≤ ‖x‖ →
      (z (inverseWidth R)).val ^ 2 * twoPoint ν x ≤ C := by
  obtain ⟨C, hC, he⟩ := magnetic_lattice_bound hν hS h (p := 2) (by linarith only [h.upper])
  obtain ⟨N, hn⟩ := eventually_atTop.mp (tendsto_inverseWidth.eventually he)
  obtain ⟨B, hB, hb⟩ := finite_width_bound (fun R => (z (inverseWidth R)).val ^ 2) N
  refine ⟨max B (C * (1 + c ^ (-(2 : ℝ)))), hB.trans_le (le_max_left _ _), ?_⟩
  intro R x hx
  rcases le_total R N with hr | hr
  · have hle : twoPoint ν x ≤ 1 := (le_abs_self _).trans (abs_spinTwoPoint_le_one ν x)
    exact ((mul_le_of_le_one_right (sq_nonneg _) hle).trans (hb R hr)).trans (le_max_left _ _)
  have ht : c ≤ (inverseWidth R).val * (‖x‖ + 1) := by
    change c ≤ (R.val : ℝ)⁻¹ * _
    rw [le_inv_mul_iff₀ (Nat.cast_pos.mpr R.pos), mul_comm]
    exact hx.trans (le_add_of_nonneg_right one_pos.le)
  exact (hn R hr x).trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hc ht (by norm_num : -(2:ℝ) ≤ 0))) hC.le).trans
      (le_max_right _ _))

/-- Cost of a normalized marked site and one window. No separation
condition is imposed on any of the sites in the window. -/
theorem width_row_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {d : ℝ}
    (hd : Δ < d) (hd' : d < 1) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ u : ℝ, ∀ o x : Site,
      ∀ Y : Finset Site, a.val * (R.val : ℝ) ≤ u → u ≤ 1 →
      (∀ y ∈ Y, a.val * ‖y - o‖ ≤ r * u) →
      (z (inverseWidth R)).val * (a.val ^ 3 * (z a).val) * (∑ y ∈ Y, twoPoint ν (y - x))
        ≤ C * u ^ (3 - d) := by
  let q := (3 * Δ - d) / 2
  have hq : 0 ≤ q := by unfold q; linarith only [h.lower, hd']
  have hq' : q < Δ := by unfold q; linarith only [hd]
  obtain ⟨A, hA, ha⟩ := width_unit_bound hν hS h hq hq'
  obtain ⟨L, hL, hl⟩ := magnetic_row_bound hν hS h (p := d + q)
    (by unfold q; linarith only [hd]) (by linarith only [hd', hq', h.upper]) r
  refine ⟨A * L, mul_pos hA hL, ?_⟩
  filter_upwards [ha, hl] with a h₁ h₂ R u o x Y hu hu' hy
  have hr : (1 : ℝ) ≤ R.val := by exact_mod_cast R.pos
  have ha' := (le_mul_of_one_le_right a.property.le hr).trans hu
  have hu₀ := a.property.trans_le ha'
  have hz := (h₁ R (hu.trans hu')).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg a.property.le (Nat.cast_nonneg _)) hu hq) hA.le) (z a).property.le)
  have hl' := h₂ u o x Y ha' hu' hy
  rw [← Finset.mul_sum] at hl'
  have hn := Finset.sum_nonneg (s := Y) (fun y _ => Threshold.twoPoint_nonneg hν (y - x))
  calc
    _ ≤ A * u ^ q * (z a).val * (a.val ^ 3 * (z a).val) * (∑ y ∈ Y, twoPoint ν (y - x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
        (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le)) hn
    _ = A * u ^ q * (a.val ^ 3 * ((z a).val ^ 2 * ∑ y ∈ Y, twoPoint ν (y - x))) := by ring
    _ ≤ A * u ^ q * (L * u ^ (3 - (d + q))) :=
      mul_le_mul_of_nonneg_left hl' (mul_nonneg hA.le (Real.rpow_nonneg hu₀.le _))
    _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add hu₀, show q + (3 - (d + q)) = 3 - d by ring]

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
