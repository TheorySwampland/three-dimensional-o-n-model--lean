module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Change
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Superposition of translates and its exchange with the form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter MeasureTheory
open scoped ContDiff Laplacian Topology BoundedContinuousFunction Convolution

variable {S : Form} {f g h k c r : Space → ℝ}

/-- The superposition of the translates of `r` with the weight `c`. -/
def blend (c r : Space → ℝ) (x : Space) : ℝ := ∫ y, c y * r (x - y)

theorem blend_eq (c r : Space → ℝ) :
    blend c r = c ⋆[ContinuousLinearMap.mul ℝ ℝ,(volume : Measure Space)] r := rfl

theorem blend_comm (c r : Space → ℝ) : blend c r = blend r c := by
  funext x
  unfold blend
  rw [← integral_sub_left_eq_self (fun y => c y * r (x - y)) volume x]
  simp only [sub_sub_cancel,mul_comm]

theorem blend_ne {x : Space} (hx : blend c r x ≠ 0) : ∃ y, c y ≠ 0 ∧ r (x - y) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine hx (integral_eq_zero_of_ae (.of_forall fun y => ?_))
  by_cases hy : c y = 0
  · simp [hy]
  · simp [hn y hy]

theorem blend_smooth (hc : Smooth c) (hr : Smooth r) : Smooth (blend c r) := by
  obtain ⟨A,_,hA⟩ := hc.radius
  obtain ⟨B,_,hB⟩ := hr.radius
  refine ⟨?_,HasCompactSupport.intro (isCompact_closedBall (0:Space) (A+B)) fun x hx => ?_⟩
  · rw [blend_eq]
    exact hr.compact.contDiff_convolution_right _ hc.smooth.continuous.locallyIntegrable hr.smooth
  · by_contra hn
    obtain ⟨y,h1,h2⟩ := blend_ne hn
    refine hx (mem_closedBall_zero_iff.mpr ?_)
    have := norm_add_le y (x - y)
    rw [add_sub_cancel] at this
    linarith [hA y h1,hB _ h2]

theorem slope_blend (hc : Smooth c) (hr : Smooth r) (i : Fin 3) :
    Propagate.slope (blend c r) i = blend c (Propagate.slope r i) := by
  funext x
  have h := hr.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hc.smooth.continuous.locallyIntegrable (μ := volume)) (hr.smooth.of_le (by simp)) x
  rw [Propagate.slope,blend_eq,h.fderiv,convolution_precompR_apply _
    hc.smooth.continuous.locallyIntegrable (hr.compact.fderiv (𝕜 := ℝ))
    (hr.smooth.continuous_fderiv (by simp))]
  rfl

theorem blend_integrable (hc : Smooth c) (hr : Smooth r) (x : Space) :
    Integrable fun y => c y * r (x - y) :=
  (hc.smooth.continuous.mul (hr.smooth.continuous.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport hc.compact.mul_right

theorem laplace_blend (hc : Smooth c) (hr : Smooth r) :
    Δ (blend c r) = blend c (Δ r) := by
  funext x
  rw [Propagate.laplace_eq (blend_smooth hc hr).smooth]
  simp only [slope_blend hc hr,slope_blend hc (hr.slope _)]
  unfold blend
  rw [← integral_finsetSum _ fun i _ => blend_integrable hc ((hr.slope i).slope i) x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Propagate.laplace_eq hr.smooth,Finset.mul_sum]

/-- The translates of a smooth function vary continuously in the form. -/
theorem shift_continuous (hS : Homogeneous S) (hr : Smooth r) (hg : Window g) (hh : Window h)
    (hk : Window k) : Continuous fun y => S (fun x => r (x - y)) g h k := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨A,hA⟩ := close_shift hr y
  obtain ⟨B,hB⟩ := close_const (𝓝 y) hg
  obtain ⟨C,hC⟩ := close_const (𝓝 y) hh
  obtain ⟨D,hD⟩ := close_const (𝓝 y) hk
  exact close_tendsto hS (hA (max (max A B) (max C D)) (by simp)) (hB _ (by simp))
    (hC _ (by simp)) (hD _ (by simp))

/-- The translates of a smooth function as a curve of bounded continuous functions. -/
def curve (hr : Smooth r) (y : Space) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => r (x - y))
    (hr.smooth.continuous.comp (continuous_id.sub continuous_const)) hr.exists_bound.choose
    fun _ => hr.exists_bound.choose_spec.2 _

theorem curve_continuous (hr : Smooth r) : Continuous (curve hr) := by
  have hu : UniformContinuous r := hr.compact.uniformContinuous_of_continuous hr.smooth.continuous
  refine Metric.continuous_iff.mpr fun y ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (by positivity)
  refine ⟨δ,hδ,fun z hz => ((BoundedContinuousFunction.dist_le (by positivity)).mpr
    fun x => (hd ?_).le).trans_lt (half_lt_self hε)⟩
  rwa [dist_sub_left]

/-- The form in its first variable, on a ball, as a functional. -/
def slot (S : Form) (R : ℝ) (g h k : Space → ℝ) : (Space →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun f := S (fun x => disk R x * f x) g h k
  map_add' a b := by
    rw [show (fun x => disk R x * (a + b) x) = (fun x => disk R x * a x) + fun x => disk R x * b x
      from funext fun x => mul_add _ _ _]
    simp only [map_add,LinearMap.add_apply]
  map_smul' t a := by
    rw [show (fun x => disk R x * (t • a) x) = t • fun x => disk R x * a x
      from funext fun x => mul_left_comm _ _ _]
    simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]

/-- The form of a superposition is the superposition of the forms. -/
theorem form_blend (hS : Homogeneous S) (hc : Smooth c) (hr : Smooth r) (hg : Window g)
    (hh : Window h) (hk : Window k) :
    S (blend c r) g h k = ∫ y, c y * S (fun x => r (x - y)) g h k := by
  obtain ⟨A,pA,hA⟩ := hc.radius
  obtain ⟨B,pB,hB⟩ := hr.radius
  obtain ⟨R1,C1,_,p1,h1⟩ := hg.exists_disk
  obtain ⟨R2,C2,_,p2,h2⟩ := hh.exists_disk
  obtain ⟨R3,C3,_,p3,h3⟩ := hk.exists_disk
  set R := max (A+B) (max R1 (max R2 R3))
  have hR : A + B ≤ R := le_max_left _ _
  have hb (f : Space →ᵇ ℝ) : ‖slot S R g h k f‖ ≤
      (C1 * C2 * C3 * S (disk R) (disk R) (disk R) (disk R)) * ‖f‖ := by
    refine (hS.abs_le_scale (disk_window R) (norm_nonneg f) p1 p2 p3 (fun x => ?_) (h1 R (by simp [R]))
      (h2 R (by simp [R])) (h3 R (by simp [R]))).trans_eq (by ring)
    rw [abs_mul,abs_of_nonneg (disk_nonneg R x),mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (disk_nonneg R x)
  let L : (Space →ᵇ ℝ) →L[ℝ] ℝ := (slot S R g h k).mkContinuous _ hb
  have hi : Integrable fun y => c y • curve hr y :=
    (hc.smooth.continuous.smul (curve_continuous hr)).integrable_of_hasCompactSupport
      hc.compact.smul_right
  have he (x : Space) : (∫ y, c y • curve hr y) x = blend c r x :=
    ((BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm hi).symm
  have hs {x y : Space} (hy : c y ≠ 0) (hx : r (x - y) ≠ 0) : ‖x‖ ≤ R := by
    have := norm_add_le y (x - y)
    rw [add_sub_cancel] at this
    linarith [hA y hy,hB _ hx]
  have h4 : L (∫ y, c y • curve hr y) = S (blend c r) g h k := by
    change S (fun x => disk R x * (∫ y, c y • curve hr y) x) g h k = _
    congr 4
    funext x
    rw [he]
    by_cases hx : blend c r x = 0
    · rw [hx,mul_zero]
    · obtain ⟨y,hy,hz⟩ := blend_ne hx
      rw [disk_one (hs hy hz),one_mul]
  rw [← h4,← L.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [map_smul,smul_eq_mul]
  by_cases hy : c y = 0
  · rw [hy,zero_mul,zero_mul]
  · congr 1
    change S (fun x => disk R x * r (x - y)) g h k = _
    congr 4
    funext x
    by_cases hx : r (x - y) = 0
    · rw [hx,mul_zero]
    · rw [disk_one (hs hy hx),one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
