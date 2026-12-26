module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Marginal
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Mean

/-! A capped difference against a polynomial density vanishes to second
order at a zero cap. Rescaling the two endpoint intervals exhibits the
remaining polynomial explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Polynomial Set
local notation "U" => Icc (0:ℝ) 1

def cap (a z : ℝ) := min z a - min (1-z) a

theorem continuous_cap (a : ℝ) : Continuous (cap a) := by unfold cap; fun_prop

theorem cap_mem {a z : ℝ} (ha : 0 ≤ a) (hz : z ∈ U) : |cap a z| ≤ 1 := by
  have hx : min z a ∈ U := ⟨le_min hz.1 ha, (min_le_left _ _).trans hz.2⟩
  have hy : min (1-z) a ∈ U :=
    ⟨le_min (sub_nonneg.mpr hz.2) ha, (min_le_left _ _).trans (sub_le_self _ hz.1)⟩
  exact abs_le.mpr ⟨by unfold cap; linarith only [hx.1,hy.2],
    by unfold cap; linarith only [hx.2,hy.1]⟩

private theorem cap_integral {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : a ∈ U) :
    (∫ z in U, f z * cap a z) =
      ∫ z in Icc (0:ℝ) a, (f (1-z) - f z) * (a-z) := by
  have h₁ : Continuous (fun z => f z * (a - min (1-z) a)) := by fun_prop
  have h₂ : Continuous (fun z => f z * (a - min z a)) := by fun_prop
  have h₃ : Continuous (fun z => f (1-z) * (a - min z a)) := by fun_prop
  have he (z : ℝ) : f z * cap a z = f z * (a - min (1-z) a) - f z * (a - min z a) := by
    rw [cap]
    ring
  simp only [he]
  rw [Slope.integral_unit_sub h₁.continuousOn h₂.continuousOn,
    ← Slope.integral_flip (fun z => f z * (a - min (1-z) a))]
  simp only [sub_sub_cancel]
  rw [← Slope.integral_unit_sub h₃.continuousOn h₂.continuousOn]
  have hs : U ∩ Icc (0:ℝ) a = Icc 0 a := inter_eq_right.mpr (Icc_subset_Icc_right ha.2)
  rw [← hs, ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  by_cases hz' : z ≤ a
  · rw [indicator_of_mem (show z ∈ Icc (0:ℝ) a from ⟨hz.1,hz'⟩), min_eq_left hz', sub_mul]
  · rw [indicator_of_notMem (show z ∉ Icc (0:ℝ) a from fun h => hz' h.2),
      min_eq_right (le_of_not_ge hz'), sub_self, mul_zero, mul_zero, sub_zero]

private theorem rescale_cap (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ z in Icc (0:ℝ) a, f z * (a-z)) =
      a ^ 2 * ∫ t in U, f (a*t) * (1-t) := by
  have he := intervalIntegral.smul_integral_comp_mul_left (fun z => f z * (a-z))
    (a := 0) (b := 1) a
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ha, smul_eq_mul, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at he
  rw [← he, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => by ring)

private theorem rescale_polynomial (P : ℝ[X]) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ a : ℝ,
      (∫ t in U, P.eval (a*t) * (1-t)) = Q.eval a := by
  let c (n : ℕ) := ∫ t in U, P.coeff n * t^n * (1-t)
  refine ⟨Slope.sectionPoly c P.natDegree, Slope.low_degree _ _, fun a => ?_⟩
  change _ = Slope.low c P.natDegree a
  simp only [Slope.low_eq, eval_eq_sum_range (p := P), Finset.sum_mul]
  have hi (n : ℕ) : Continuous fun t : ℝ => P.coeff n * (a*t)^n * (1-t) := by fun_prop
  rw [integral_finsetSum _ (fun n _ => (hi n).continuousOn.integrableOn_Icc)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show c n = ∫ t in U, P.coeff n * t^n * (1-t) from rfl, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun t => by simp only [mul_pow]; ring)

theorem cap_polynomial (P : ℝ[X]) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ a ∈ U,
      (∫ t in U, P.eval t * cap a t) = a ^ 2 * Q.eval a := by
  obtain ⟨Q,hQ,he⟩ := rescale_polynomial (P.comp (1-X) - P)
  refine ⟨Q, hQ.trans ((natDegree_sub_le _ _).trans (max_le ?_ le_rfl)), fun a ha => ?_⟩
  · exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ reflected_degree).trans_eq (Nat.mul_one _))
  · rw [cap_integral P.continuous ha,
      rescale_cap (fun z => P.eval (1-z) - P.eval z) ha.1, ← he]
    simp only [eval_sub, eval_comp, eval_one, eval_X]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
