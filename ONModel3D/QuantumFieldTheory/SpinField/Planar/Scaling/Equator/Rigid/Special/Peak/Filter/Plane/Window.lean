module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! A smooth kernel on a fixed compact window varies smoothly in the
uniform norm. The derivative estimate is uniform over that window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane.Window

open Filter Set ContinuousLinearMap
open scoped Topology ContDiff

variable {E F Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Set Z} [CompactSpace K] {U : Set E}

private def applyAt (f : C(K,E →L[ℝ] F)) : E →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun z => f z v,f.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun z => map_add (f z) v w
      map_smul' := fun c v => ContinuousMap.ext fun z => map_smul (f z) c v }
    ‖f‖ fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun z =>
      (f z).le_of_opNorm_le (f.norm_coe_le_norm z) v

private def transposeMap : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := applyAt (K := K) (E := E) (F := F)
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
    1 fun f : C(K,E →L[ℝ] F) => by
      change ‖applyAt f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      refine (applyAt f).opNorm_le_bound (norm_nonneg f) ?_
      intro v
      refine (ContinuousMap.norm_le (applyAt f v) (mul_nonneg (norm_nonneg f)
        (norm_nonneg v))).mpr fun z => ?_
      exact (f z).le_of_opNorm_le (f.norm_coe_le_norm z) v

omit [NormedSpace ℝ Z] in
private theorem derivative {f : E → C(K,F)} {D : E → C(K,E →L[ℝ] F)} {x : E}
    (hc : ContinuousAt D x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ z : K, HasFDerivAt (fun t => f t z) (D y z) y) :
    HasFDerivAt f (transposeMap (D x)) x := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  have hh : ∀ᶠ y in 𝓝 x, D y ∈ Metric.ball (D x) ε := by
    exact hc.tendsto (Metric.ball_mem_nhds (D x) hε)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hd.and hh)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun z => ?_
  change ‖f y z - f x z - D x z (y-x)‖ ≤ ε*‖y-x‖
  refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y => f y z) (f' := fun y => D y z) (φ := D x z) (C := ε)
    (fun t ht => ((hb ht).1 z).hasFDerivWithinAt) ?_ (Metric.mem_ball_self hr) hy
  intro t ht
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := D t) (g := D x) z).trans
    (show dist (D t) (D x) < ε from (hb ht).2).le

open Classical in
/-- A continuous section on the fixed compact set. Only parameters
where the joint function is smooth will be used. -/
def sectionAt (K : Set Z) (f : E × Z → F) (x : E) : C(K,F) :=
  if h : Continuous (fun z : K => f (x,z.val)) then ⟨_,h⟩ else 0

variable {f : E × Z → F}

omit [CompactSpace K] in
theorem section_apply {x : E} (h : ∀ z ∈ K, ContDiffAt ℝ ∞ f (x,z)) (z : K) :
    sectionAt K f x z = f (x,z.val) := by
  have hc : Continuous (fun z : K => f (x,z.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h y y.property).continuousAt.comp
      (f := fun z : K => (x,z.val)) (continuous_const.prodMk continuous_subtypeVal).continuousAt
  rw [sectionAt,dite_eq_left hc]
  rfl

omit [CompactSpace K] in
private theorem sections_continuous (h : ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ f (x,z)) :
    ContinuousOn (sectionAt K f) U := by
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  have hc : ContinuousOn (fun p : E × K => f (p.1,p.2.val)) (U ×ˢ univ) := by
    intro p hp
    exact ((h _ hp.1 _ p.2.property).continuousAt.comp
      (f := fun q : E × K => (q.1,q.2.val))
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt).continuousWithinAt
  exact hc.congr fun p hp => section_apply (h _ hp.1) _

private def sourceDerivative (f : E × Z → F) (p : E × Z) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (inl ℝ E Z)

omit [CompactSpace K] in
private theorem source_smooth (h : ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ f (x,z)) :
    ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ (sourceDerivative f) (x,z) := by
  intro x hx z hz
  exact ((h _ hx _ hz).fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).clm_comp contDiffAt_const

private theorem section_deriv (hu : IsOpen U)
    (h : ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ f (x,z)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (sectionAt K f) (transposeMap (sectionAt K (sourceDerivative f) x)) x := by
  refine derivative ((sections_continuous (source_smooth h)).continuousAt (hu.mem_nhds hx)) ?_
  filter_upwards [hu.mem_nhds hx] with y hy z
  rw [section_apply (source_smooth h y hy)]
  have h₁ := (h y hy _ z.property).differentiableAt (by simp)
  have hd := h₁.hasFDerivAt.comp (f := fun a : E => (a,z.val)) y (hasFDerivAt_prodMk_left y z.val)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hu.mem_nhds hy] with a ha
  exact section_apply (h a ha) z

/-- Joint smoothness in an open neighborhood of each section gives
smooth dependence on the parameters in the sup norm. -/
theorem smooth (hu : IsOpen U) (h : ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ f (x,z)) :
    ContDiffOn ℝ ∞ (sectionAt K f) U := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr (sections_continuous h)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun x hx => (section_deriv hu h hx).differentiableAt.differentiableWithinAt,
      fun he => absurd he (by simp),?_⟩
    have h₁ : ContDiffOn ℝ n (sectionAt K (sourceDerivative f)) U := ih (source_smooth h)
    have h₂ : ContDiff ℝ n (transposeMap (E := E) (K := K) (F := F)) :=
      ContinuousLinearMap.contDiff _
    have h₃ : ContDiffOn ℝ n (fun x => transposeMap (sectionAt K (sourceDerivative f) x)) U :=
      h₂.comp_contDiffOn h₁
    exact h₃.congr fun x hx => (section_deriv hu h hx).fderiv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane.Window
end
