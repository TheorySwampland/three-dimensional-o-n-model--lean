module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Segment
import Mathlib.Tactic

/-! An endpoint Cauchy inequality controls all continuous observables
of the retained segment with the same total variation bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter
open FixedCenter.Large.Cylinder
open scoped Topology

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℝ)} {m n : ℕ}

theorem segment_one (μ : Measure Y) [IsProbabilityMeasure μ] (K : C(Y × Y, ℝ))
    (m : ℕ) (R : C(Y × Y, ℝ)) :
    segment μ K (m+1) R (fun _ => 1) =
      ∫ p, power μ K m p * R p ∂μ.prod μ := by
  simp only [segment, one_mul]
  rw [integral_path, integral_prod (fun p => power μ K m p * R p) (integrable_of_continuous _
    ((power μ K m).continuous.mul R.continuous))]

omit [T2Space Y] in
theorem square_prod (μ : Measure Y) [IsProbabilityMeasure μ] (R : C(Y × Y, ℝ)) :
    (∫ p, R p ^ 2 ∂μ.prod μ) = square μ R := by
  rw [integral_prod (fun p => R p ^ 2) (integrable_of_continuous _ (R.continuous.pow 2))]
  simp only [square, Real.norm_eq_abs, sq_abs]

private theorem segment_abs (hK : ∀ z, 0 < K z)
    {F : (Fin (m+2) → Y) → ℝ} (hF : Continuous F) (hb : ∀ s, |F s| ≤ 1)
    (R : C(Y × Y, ℝ)) :
    |segment μ K (m+1) R F| ≤ ∫ p, power μ K m p * |R p| ∂μ.prod μ := by
  refine LE.le.trans_eq ?_ (segment_one μ K m (⟨_,R.continuous.abs⟩ : C(Y × Y, ℝ)))
  have hc : Continuous (fun s : Fin (m+2) → Y => R (s 0, s (Fin.last (m+1)))) :=
    R.continuous.comp ((continuous_apply (0 : Fin (m+2))).prodMk
    (continuous_apply (Fin.last (m+1))))
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (integrable_of_continuous _ (((hF.mul (continuous_path K)).mul hc).abs))
    (integrable_of_continuous _ ((continuous_const.mul (continuous_path K)).mul hc.abs)) fun s => ?_
  have hn : 0 ≤ path K s := Finset.prod_nonneg fun _ _ => (hK _).le
  simp only [abs_mul, one_mul, ContinuousMap.coe_mk, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn (hb _)) (abs_nonneg _)

theorem segment_variation (hK : ∀ z, 0 < K z)
    {F : (Fin (m+2) → Y) → ℝ} (hF : Continuous F) (hb : ∀ s, |F s| ≤ 1)
    (A B : C(Y × Y, ℝ)) (Z W : ℝ) :
    (segment μ K (m+1) A F / Z - segment μ K (m+1) B F / W)^2 ≤
      square μ (power μ K m) * ∫ p, (A p / Z - B p / W)^2 ∂μ.prod μ := by
  let D : C(Y × Y, ℝ) :=
    ⟨_, (A.continuous.div_const Z).sub (B.continuous.div_const W)⟩
  have hi (R : C(Y × Y, ℝ)) : Continuous (fun s : Fin (m+2) → Y =>
      F s * path K s * R (s 0, s (Fin.last (m+1)))) :=
    (hF.mul (continuous_path K)).mul (R.continuous.comp ((continuous_apply 0).prodMk
      (continuous_apply (Fin.last (m+1)))))
  have he : segment μ K (m+1) A F / Z - segment μ K (m+1) B F / W =
      segment μ K (m+1) D F := by
    unfold segment
    rw [← integral_div, ← integral_div,
      ← integral_sub ((integrable_of_continuous _ (hi A)).div_const _)
        ((integrable_of_continuous _ (hi B)).div_const _)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [D, ContinuousMap.coe_mk, Pi.sub_apply, mul_sub, mul_div_assoc]
  have hs := sq_integral_mul_le (ρ := μ.prod μ) (power μ K m).continuous D.continuous.abs
  simp only [sq_abs, square_prod μ (power μ K m)] at hs
  rw [he, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (segment_abs hK hF hb D) 2).trans hs

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
