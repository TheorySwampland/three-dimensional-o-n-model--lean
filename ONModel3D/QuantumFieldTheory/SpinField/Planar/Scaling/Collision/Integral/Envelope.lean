module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Integrate the singularity in the difference variable near the diagonal.
The tail only needs the product of the two integrable grid bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory QFTInfra.Foundation

variable {p : ℝ}

private theorem integrable_near (hp : p < 3) :
    Integrable ((Metric.closedBall (0 : Point 2) 1).indicator (fun x => ‖x‖ ^ (-p))) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integrable_indicator_iff measurableSet_closedBall]
  refine LocallyIntegrable.integrableOn_isCompact ?_ (isCompact_closedBall _ _)
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := p) (by omega)
    (by simpa [hdim]) (Eventually.of_forall fun x => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]

/-- Test the pair kernel against two integrable weights, the second bounded.
The weights may have noncompact support. -/
theorem integrable_envelope_of (hp : 0 < p) (hp' : p < 3)
    {f g : Point 2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (mf : Measurable f) (mg : Measurable g) {C : ℝ} (hb : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun u : Point 2 × Point 2 =>
      (1 + ‖u.1 - u.2‖ ^ (-p)) * f u.1 * g u.2) := by
  let A := Metric.closedBall (0 : Point 2) 1
  let k := A.indicator (fun x => ‖x‖ ^ (-p))
  have hk : Integrable k := integrable_near hp'
  have hnear := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    (hf.norm.mul_prod hk)
  rw [Measure.volume_eq_prod]
  refine (((hf.norm.mul_prod hg.norm).const_mul 2).add (hnear.mul_const C)).mono'
    (by fun_prop) (Eventually.of_forall fun u => ?_)
  change ‖(1 + ‖u.1 - u.2‖ ^ (-p)) * f u.1 * g u.2‖ ≤
    2 * (‖f u.1‖ * ‖g u.2‖) + ‖f u.1‖ * k (u.2 - u.1) * C
  rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_sub_rev]
  by_cases hm : u.2 - u.1 ∈ A
  · rw [show k (u.2 - u.1) = _ from Set.indicator_of_mem hm _]
    have hh := mul_le_mul_of_nonneg_left (hb u.2)
      (show 0 ≤ ‖f u.1‖ * ‖u.2 - u.1‖ ^ (-p) by positivity)
    linarith only [hh,mul_nonneg (norm_nonneg (f u.1)) (norm_nonneg (g u.2))]
  · have hx : 1 ≤ ‖u.2-u.1‖ := le_of_not_ge (by simpa [A,Metric.mem_closedBall] using hm)
    rw [show k (u.2 - u.1) = 0 from Set.indicator_of_notMem hm _,mul_zero,zero_mul,add_zero,
      mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only
      [Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hp.le)]) (by positivity)

/-- The same envelope is integrable on every compact observation set. -/
theorem integrableOn_envelope (hp : 0 < p) (hp' : p < 3)
    {K : Set (Point 2 × Point 2)} (hK : IsCompact K) :
    IntegrableOn (fun u : Point 2 × Point 2 => 1 + ‖u.1 - u.2‖ ^ (-p)) K := by
  have hA := hK.image continuous_fst
  have hB := hK.image continuous_snd
  have h (D : Set (Point 2)) (hd : IsCompact D) :
      Integrable (D.indicator (fun _ => (1:ℝ))) ∧ Measurable (D.indicator (fun _ => (1:ℝ))) :=
    ⟨(integrable_indicator_iff hd.measurableSet).mpr (integrableOn_const hd.measure_lt_top.ne),
      measurable_const.indicator hd.measurableSet⟩
  have hf := h _ hA
  have hg := h _ hB
  have he := integrable_envelope_of hp hp' hf.1 hg.1 hf.2 hg.2 (C := 1) (by
    intro y
    by_cases hy : y ∈ Prod.snd '' K <;> simp [hy])
  refine he.integrableOn.congr_fun ?_ hK.measurableSet
  intro u hu
  dsimp only
  rw [Set.indicator_of_mem (Set.mem_image_of_mem Prod.fst hu),
    Set.indicator_of_mem (Set.mem_image_of_mem Prod.snd hu),mul_one,mul_one]

theorem integrable_envelope (hp : 0 < p) (hp' : p < 3) (f g : RealTest) :
    Integrable (fun u : Point 2 × Point 2 =>
      (1 + ‖u.1 - u.2‖ ^ (-p)) * gridBound f u.1 * gridBound g u.2) := by
  refine integrable_envelope_of hp hp' (integrable_gridBound f) (integrable_gridBound g)
    (by unfold gridBound; fun_prop) (by unfold gridBound; fun_prop)
    (C := 2^4 * (2^4 * testSize g)) (fun y => ?_)
  have hs := apply_nonneg testSize g
  rw [gridBound,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
