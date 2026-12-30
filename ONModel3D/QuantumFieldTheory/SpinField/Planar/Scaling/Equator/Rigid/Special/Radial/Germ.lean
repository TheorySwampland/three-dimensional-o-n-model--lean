module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Field
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The smeared point fields form a heated field: heat factors pass through the
translations, and the time derivative falls on the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {κ : Type*} [Fintype κ]
    {B : κ → H →L[ℂ] H} {h : κ → Test} {v : H}

/-- The translations in time. -/
def time (R : ℝ × ℂ → Motion H) (t : ℝ) : Motion H := R (t,0)

private def step (s : ℝ) : ℝ × ℂ := (s,0)

private theorem test_deriv (g : Test) (p : ℝ × ℂ) (s : ℝ) :
    HasDerivAt (fun s => g.toFun (p - step s)) (g.back.toFun (p - step s)) s := by
  have h₁ : HasDerivAt (fun s : ℝ => p - step s) (-(1,0)) s := by
    have h₂ : HasDerivAt step ((1:ℝ),(0:ℂ)) s := (hasDerivAt_id' s).prodMk (hasDerivAt_const s (0:ℂ))
    exact h₂.const_sub p
  have h₃ := (g.smooth.differentiable (by simp) (p - step s)).hasFDerivAt.comp_hasDerivAt s h₁
  rwa [map_neg] at h₃

private theorem test_bound (g : Test) : ∃ C r : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) p, |s| ≤ 1 →
    |g.toFun (p - step s)| ≤ (Metric.closedBall 0 r).indicator (fun _ => C) p := by
  obtain ⟨C,hC⟩ := g.compact.exists_bound_of_continuous g.smooth.continuous
  obtain ⟨r,hr⟩ := g.compact.isCompact.isBounded.subset_closedBall 0
  refine ⟨C,r+1,(norm_nonneg _).trans (hC 0),fun s p hs => ?_⟩
  by_cases hp : p ∈ Metric.closedBall 0 (r+1)
  · rw [indicator_of_mem hp]
    exact hC _
  · rw [indicator_of_notMem hp]
    have hz : g.toFun (p - step s) = 0 := by
      by_contra hn
      have h₁ := hr (subset_tsupport _ hn)
      rw [mem_closedBall_zero_iff] at h₁ hp
      have h₂ : ‖step s‖ ≤ 1 := by
        rw [step,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
        exact hs
      exact hp (by
        have h₃ := norm_add_le (p - step s) (step s)
        rw [sub_add_cancel] at h₃
        linarith)
    rw [hz,abs_zero]

variable [CompleteSpace H]

private theorem moved_smeared (hR : Shift R) (B : κ → H →L[ℂ] H) (h : κ → Test) (v : H) (s : ℝ) :
    time R s (smeared hR B h v) =
      ∫ p, ∑ k, (h k).toFun (p - step s) • R p (B k (R (-p) (time R s v))) := by
  have : (volume : Measure (ℝ × ℂ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [smeared_apply]
  change (R (step s)).toLinearIsometry.toContinuousLinearMap (∫ p, slice R B h v p) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (slice_integrable hR B h v),
    ← integral_sub_right_eq_self _ (step s)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change R (step s) (∑ k, (h k).toFun (p - step s) • R (p - step s) (B k (R (-(p - step s)) v))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ := (R (step s)).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower
    ((h k).toFun (p - step s)) (R (p - step s) (B k (R (-(p - step s)) v)))
  refine h₁.trans (congrArg _ ?_)
  have h₂ (w : H) : R (step s) (R (p - step s) w) = R p w := by
    have := DFunLike.congr_fun (hR.add (step s) (p - step s)) w
    rw [add_sub_cancel] at this
    exact this.symm
  have h₃ : R (-(p - step s)) v = R (-p) (time R s v) := by
    have := DFunLike.congr_fun (hR.add (-p) (step s)) v
    rwa [show -p + step s = -(p - step s) by abel] at this
  exact (h₂ _).trans (by rw [h₃])

/-- The time derivative of a smeared operator falls on the test and on the vector. -/
theorem smeared_deriv (hR : Shift R) {w : H} (hv : ∀ s, HasDerivAt (fun s => time R s v) (time R s w) s) :
    HasDerivAt (fun s => time R s (smeared hR B h v))
      (smeared hR B (fun k => (h k).back) v + smeared hR B h w) 0 := by
  rw [funext (moved_smeared hR B h v)]
  choose C₀ r₀ hC₀ hb₀ using fun k => test_bound (h k)
  choose C₁ r₁ hC₁ hb₁ using fun k => test_bound (h k).back
  let F (s : ℝ) (p : ℝ × ℂ) := ∑ k, (h k).toFun (p - step s) • R p (B k (R (-p) (time R s v)))
  let F' (s : ℝ) (p : ℝ × ℂ) := ∑ k, ((h k).toFun (p - step s) • R p (B k (R (-p) (time R s w))) +
    (h k).back.toFun (p - step s) • R p (B k (R (-p) (time R s v))))
  let G (p : ℝ × ℂ) := ∑ k, ((Metric.closedBall 0 (r₀ k)).indicator (fun _ => C₀ k) p * (‖B k‖ * ‖w‖) +
    (Metric.closedBall 0 (r₁ k)).indicator (fun _ => C₁ k) p * (‖B k‖ * ‖v‖))
  have hcont (u : H) (s : ℝ) (k : κ) : Continuous fun p => R p (B k (R (-p) (time R s u))) :=
    hR.joint.comp (continuous_id.prodMk ((B k).continuous.comp ((hR.strong _).comp continuous_neg)))
  have hF (s : ℝ) : Continuous (F s) := continuous_finsetSum _ fun k _ =>
    ((h k).smooth.continuous.comp (continuous_sub_right _)).smul (hcont v s k)
  have hF' : Continuous (F' 0) := continuous_finsetSum _ fun k _ =>
    (((h k).smooth.continuous.comp (continuous_sub_right _)).smul (hcont w 0 k)).add
      (((h k).back.smooth.continuous.comp (continuous_sub_right _)).smul (hcont v 0 k))
  have hG : Integrable G := integrable_finsetSum _ fun k _ =>
    (((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)).mul_const _).add
    (((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)).mul_const _)
  have hnorm (u : H) (s : ℝ) (p : ℝ × ℂ) (k : κ) : ‖R p (B k (R (-p) (time R s u)))‖ ≤ ‖B k‖ * ‖u‖ := by
    rw [(R p).norm_map]
    exact ((B k).le_opNorm _).trans_eq (by rw [(R (-p)).norm_map,(time R s).norm_map])
  have hi : Integrable (F 0) := by
    have he : F 0 = slice R B h v := by
      funext p
      have h₀ : step 0 = 0 := rfl
      have h₁ : time R 0 v = v := by rw [time]; exact DFunLike.congr_fun hR.zero v
      simp only [F,slice,h₀,sub_zero,h₁]
    rw [he]
    exact slice_integrable hR B h v
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := G)
    (x₀ := (0:ℝ)) (Metric.ball_mem_nhds 0 one_pos)
    (.of_forall fun s => (hF s).aestronglyMeasurable) hi hF'.aestronglyMeasurable
    (.of_forall fun p s hs => ?_) hG (.of_forall fun p s _ => ?_)).2
  · refine hd.congr_deriv ?_
    rw [smeared_apply,smeared_apply,← integral_add (slice_integrable hR B _ v)
      (slice_integrable hR B h w)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have h₀ : step 0 = 0 := rfl
    have h₁ (u : H) : time R 0 u = u := by rw [time]; exact DFunLike.congr_fun hR.zero u
    simp only [F',slice,h₀,sub_zero,h₁,Finset.sum_add_distrib]
    exact add_comm _ _
  · rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hb₀ k s p hs.le) (hnorm w s p k) (norm_nonneg _)
        (indicator_nonneg (fun _ _ => hC₀ k) _)
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hb₁ k s p hs.le) (hnorm v s p k) (norm_nonneg _)
        (indicator_nonneg (fun _ _ => hC₁ k) _)
  · refine HasDerivAt.fun_sum fun k _ => ?_
    let L : H →L[ℂ] H := (R p).toLinearIsometry.toContinuousLinearMap ∘L B k ∘L
      (R (-p)).toLinearIsometry.toContinuousLinearMap
    exact (test_deriv (h k) p s).smul ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hv s))

private theorem heat_slice (hR : Shift R) {T : H →L[ℂ] H} (hT : ∀ p v, T (R p v) = R p (T v))
    (B : κ → H →L[ℂ] H) (h : κ → Test) :
    T * smeared hR B h = smeared hR (fun k => T * B k) h := by
  ext v
  change T (∫ p, slice R B h v p) = ∫ p, slice R (fun k => T * B k) h v p
  rw [← T.integral_comp_comm (slice_integrable hR B h v)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change T (∑ k, _) = ∑ k, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [T.map_smul_of_tower,hT]
  rfl

omit [CompleteSpace H] in
private theorem slice_heat (hR : Shift R) {T : H →L[ℂ] H} (hT : ∀ p v, T (R p v) = R p (T v))
    (B : κ → H →L[ℂ] H) (h : κ → Test) :
    smeared hR B h * T = smeared hR (fun k => B k * T) h := by
  ext v
  change ∫ p, slice R B h (T v) p = ∫ p, slice R (fun k => B k * T) h v p
  refine integral_congr_ae (.of_forall fun p => Finset.sum_congr rfl fun k _ => ?_)
  change _ • R p (B k (R (-p) (T v))) = _ • R p (B k (T (R (-p) v)))
  rw [hT]

/-- The smeared fields of a germ as a heated field. -/
def Germ.heated (g : Germ R heat κ) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) :
    Heated (time R) heat (κ → Test) where
  dot h k := (h k).back
  op h a b := smeared hR (fun k => g.op k a b) h
  left h {a b c} ha hb hc' := by
    rw [heat_slice hR (hT c hc')]
    exact congrArg (smeared hR · h) (funext fun k => g.left k ha hb hc')
  right h {a b c} ha hb hc' := by
    rw [slice_heat hR (hT c hc')]
    exact congrArg (smeared hR · h) (funext fun k => g.right k ha hb hc')
  order := g.order
  bound h := by
    choose C hC hb using g.bound
    refine ⟨∑ k, C k * ∫ p, |(h k).toFun p|,Finset.sum_nonneg fun k _ =>
      mul_nonneg (hC k) (integral_nonneg fun _ => abs_nonneg _),fun a ha => ?_⟩
    refine (smeared_norm hR _ h).trans ?_
    rw [mass,Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hb k a ha) (integral_nonneg fun _ => abs_nonneg _)
  moving h {a b} ha hb v hv := by
    have hd (s : ℝ) : HasDerivAt (fun s => time R s v)
        (time R s (deriv (fun s => time R s v) 0)) s := by
      have h₀ : HasDerivAt (fun s => time R s v) (deriv (fun s => time R s v) 0) (s - s) := by
        rw [sub_self]
        exact ((mem_orbit.mp hv).differentiable (by simp) 0).hasDerivAt
      have h₁ := ((time R s).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (h₀.comp_sub_const s s)
      refine h₁.congr_of_eventuallyEq (.of_forall fun r => ?_)
      change R (r,0) v = R (s,0) (R (r-s,0) v)
      have h₂ := DFunLike.congr_fun (hR.add (s,0) (r-s,0)) v
      rwa [Prod.mk_add_mk,add_sub_cancel,add_zero] at h₂
    have h₁ := smeared_deriv (B := fun k => g.op k a b) (h := h) hR hd
    rw [energy,h₁.deriv,energy,map_smul,smul_add,neg_smul,neg_smul]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
