module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Velocity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


namespace Gram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : E → H} {s : Set E} {x y : E}

/-! In a finite dimensional parameter space, the line derivatives
of a smooth Gram family assemble into a continuous Fréchet derivative. -/

theorem Smooth.continuousAt (h : Smooth f s) (hx : x ∈ s) : ContinuousAt f x := by
  have hg := (h.2 x hx x hx).continuousAt
  have hd := hg.tendsto.comp (tendsto_id.prodMk_nhds tendsto_id)
  have hc := hg.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he := ((hd.sub (hc.const_mul 2)).add_const ⟪f x, f x⟫_ℝ)
  rw [show ⟪f x, f x⟫_ℝ - 2 * ⟪f x, f x⟫_ℝ + ⟪f x, f x⟫_ℝ = 0 by ring] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, id_eq, real_inner_self_eq_norm_sq, ← norm_sub_sq_real,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt

variable [FiniteDimensional ℝ E]

def grad (f : E → H) (x : E) : E →L[ℝ] H :=
  ∑ i, ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.smulRight
    (vel f (Module.finBasis ℝ E i) x)

theorem grad_apply (f : E → H) (x v : E) :
    grad f x v = ∑ i, ((Module.finBasis ℝ E).repr v) i •
      vel f (Module.finBasis ℝ E i) x := by
  rw [grad, sum_apply]
  rfl

variable [CompleteSpace H]

theorem Smooth.grad_apply (h : Smooth f s) (hx : x ∈ s) (v : E) :
    grad f x v = vel f v x := by
  let b := Module.finBasis ℝ E
  let z := grad f x v - vel f v x
  have hz : ∀ y ∈ s, ⟪z, f y⟫_ℝ = 0 := by
    intro y hy
    let L := fderiv ℝ (fun p : E × E => ⟪f p.1, f p.2⟫_ℝ) (x,y)
    have hv : (∑ i, (b.repr v) i • (b i, (0:E))) = (v,0) := by
      apply Prod.ext
      · simp [Prod.fst_sum, b.sum_repr]
      · simp [Prod.snd_sum]
    dsimp only [z]
    rw [inner_sub_left, sub_eq_zero, Gram.grad_apply, sum_inner]
    simp only [real_inner_smul_left, h.inner_vel hx hy]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L hv
  have he : ⟪z,z⟫_ℝ = 0 := by
    change ⟪z, grad f x v - vel f v x⟫_ℝ = 0
    rw [inner_sub_right, Gram.grad_apply, inner_sum]
    simp only [real_inner_smul_right, h.zero hx _ hz, mul_zero, Finset.sum_const_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
theorem Smooth.zero_order (h : Smooth f s) (hx : x ∈ s) :
    ContDiffAt ℝ 0 f x :=
  contDiffAt_zero.mpr ⟨s, h.1.mem_nhds hx, fun _ hy => (h.continuousAt hy).continuousWithinAt⟩

omit [CompleteSpace H] in
theorem grad_regular {n : ℕ∞ω} (h : ∀ v : E, ContDiffAt ℝ n (vel f v) x) :
    ContDiffAt ℝ n (grad f) x := by
  unfold grad
  exact ContDiffAt.sum fun _ _ => contDiffAt_const.smulRight (h _)

theorem Smooth.continuous_grad (h : Smooth f s) (hx : x ∈ s) :
    ContinuousAt (grad f) x :=
  (grad_regular (n := 0) (fun v => (h.velocity v).zero_order hx)).continuousAt

theorem Smooth.segment (h : Smooth f s) {a : ℝ} {v : E} (ha : x + a • v ∈ s) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (grad f (x + a • v) v) a := by
  have hd := (h.line ha v).scomp_of_eq a ((hasDerivAt_id' a).sub_const a)
    (by simp)
  rw [one_smul, ← h.grad_apply ha] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [add_assoc, ← add_smul, add_sub_cancel]

theorem Smooth.hasFDerivAt (h : Smooth f s) (hx : x ∈ s) :
    HasFDerivAt f (grad f x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (h.1.mem_nhds hx) ((h.continuous_grad hx) (Metric.ball_mem_nhds _ hc)))
  filter_upwards [Metric.ball_mem_nhds (0:E) hd] with v hv
  have hu (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
      x + a • v ∈ s ∧ ‖grad f (x + a • v) - grad f x‖ < c := by
    have hm : x + a • v ∈ Metric.ball x d := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt
        (by simpa [Metric.mem_ball] using hv)
    exact ⟨(hb hm).1, by rw [← dist_eq_norm]; exact (hb hm).2⟩

  have hg (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => f (x + t • v) - t • grad f x v)
        ((grad f (x + a • v) - grad f x) v) (Set.Icc (0:ℝ) 1) a := by
    simpa only [sub_apply, one_smul, Pi.sub_def] using
      ((h.segment (hu a ha).1).sub ((hasDerivAt_id' a).smul_const (grad f x v))).hasDerivWithinAt
        (s := Set.Icc (0:ℝ) 1)
  have hl (a : ℝ) (ha : a ∈ Set.Ico (0:ℝ) 1) :
      ‖(grad f (x + a • v) - grad f x) v‖ ≤ c * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hu a (Set.Ico_subset_Icc_self ha)).2.le (norm_nonneg _))
  simpa only [one_smul, zero_smul, add_zero, sub_zero, mul_one, sub_right_comm] using
    norm_image_sub_le_of_norm_deriv_le_segment' hg hl 1 (Set.right_mem_Icc.mpr zero_le_one)


theorem Smooth.contDiffAt (h : Smooth f s) (hx : x ∈ s) : ContDiffAt ℝ ∞ f x := by
  rw [contDiffAt_infty]
  intro m
  induction m generalizing f with
  | zero => exact h.zero_order hx
  | succ m ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨grad f, ⟨s, h.1.mem_nhds hx, fun _ hy => h.hasFDerivAt hy⟩,
      grad_regular (fun v => ih (h.velocity v))⟩

end Gram

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
