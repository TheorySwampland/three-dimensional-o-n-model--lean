module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Scale

/-!
# An integrable bound outside the report ball

The prior producing the report is arbitrary. The tail estimate needs
only one-coordinate exponential moments and the added Gaussian noise.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.FixedCenter.Large.Window (noise)

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {S : I → Ω → ℝ} {c B L r : ℝ}

def barrier (c r : ℝ) (S : I → Ω → ℝ) (p : Ω × (I → ℝ)) : ℝ :=
  Real.exp (-(c * r ^ 2)) * mass c S p.1 + outside r p.2

omit [MeasurableSpace Ω] in
theorem barrier_nonneg (c r : ℝ) (S : I → Ω → ℝ) (p : Ω × (I → ℝ)) :
    0 ≤ barrier c r S p :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (mass_one c S p.1)))
    (outside_nonneg _ _)

omit [MeasurableSpace Ω] in
private theorem barrier_mass (hc : 0 < c) {ω : Ω} {i : I} (h : r < |S i ω|) (hr : 0 ≤ r) :
    1 ≤ Real.exp (-(c * r ^ 2)) * mass c S ω := by
  obtain ⟨A, _, ha, he⟩ := mass_max c S ω
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff, add_comm, ← sub_eq_add_neg, sub_nonneg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (h.le.trans (ha i)) _) hc.le

omit [MeasurableSpace Ω] in
theorem barrier_one (hc : 0 < c) (hr : 0 ≤ r) (p : Ω × (I → ℝ))
    (h : Fintype.card I * (2 * r) ^ 2 < ∑ i, (S i p.1 + p.2 i) ^ 2) :
    1 ≤ barrier c r S p := by
  by_cases hs : ∀ i, |S i p.1| ≤ r
  · by_cases ht : ∀ i, |p.2 i| ≤ r
    · exfalso
      refine h.not_ge ((Finset.sum_le_sum (g := fun _ => (2 * r)^2) (fun i _ => ?_)).trans_eq ?_)
      · calc
          _ = |S i p.1 + p.2 i| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
              ((add_le_add (hs i) (ht i)).trans_eq (two_mul _).symm)) _
      · simp
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le
      (zero_le_one.trans (mass_one c S p.1))) (outside_one hr hi)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  exact le_add_of_le_of_nonneg (barrier_mass hc hi hr) (outside_nonneg _ _)

theorem barrier_integrable (h : ∀ i, Posterior.Controlled ν c B (S i)) (r : ℝ) :
    Integrable (barrier c r S) (ν.toMeasure.prod (noise I)) :=
  (((integrable_mass h).comp_fst (noise I)).const_mul _).add
    ((outside_integrable r).comp_snd ν.toMeasure)

theorem barrier_integral (h : ∀ i, Posterior.Controlled ν c B (S i)) (r : ℝ) :
    (∫ p, barrier c r S p ∂(ν.toMeasure.prod (noise I))) ≤
      Real.exp (-(c * r ^ 2)) * (1 + Fintype.card I * B) +
        2 * Fintype.card I * Real.exp (-(r ^ 2) / 2) := by
  unfold barrier
  rw [integral_add (((integrable_mass h).comp_fst (noise I)).const_mul _)
    ((outside_integrable r).comp_snd ν.toMeasure), integral_const_mul,
    integral_fun_fst (mass c S), integral_fun_snd (outside r), probReal_univ, probReal_univ,
    one_smul, one_smul, outside_value]
  exact add_le_add (mul_le_mul_of_nonneg_left (integral_mass h) (Real.exp_pos _).le) le_rfl

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
