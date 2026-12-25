module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Blend
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Move
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exchange of a superposition between the two inner windows, and the concentration of
one of them at a point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter MeasureTheory
open scoped ContDiff Laplacian Topology

variable {S : Form} {f p q r : Space → ℝ}

/-- Small translations of the inner pair do not change the form with the outer window `f`. -/
def Fixed (S : Form) (f : Space → ℝ) : Prop :=
  ∀ p q : Space → ℝ, Core (1/16) p → Core (1/16) q → ∀ a : Space, ‖a‖ ≤ 1/16 →
    S (Δ fun x => p (x - a)) (Δ fun x => q (x - a)) f f = S (Δ p) (Δ q) f f

theorem blend_even (hp : ∀ x, p (-x) = p x) (hq : ∀ x, q (-x) = q x) (x : Space) :
    blend q p (-x) = blend q p x := by
  unfold blend
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [hq]
  rw [← hp,show -(-x - -y) = x - y by abel]

theorem blend_core {s t : ℝ} (hq : Core s q) (hp : Core t p) : Core (s+t) (blend q p) :=
  ⟨blend_smooth hq.smooth hp.smooth,fun x hx => by
    obtain ⟨y,h1,h2⟩ := blend_ne hx
    have := norm_add_le y (x - y)
    rw [add_sub_cancel] at this
    linarith [hq.inside y h1,hp.inside _ h2]⟩

theorem blend_exchange (hS : Homogeneous S) (hf : Smooth f) (hm : Fixed S f)
    (hp : Core (1/32) p) (hq : Core (1/32) q) (he : ∀ x, q (-x) = q x) (hr : Core (1/32) r) :
    S (Δ (blend q p)) (Δ r) f f = ∫ y, r y * S (fun x => (Δ q) (x - y)) (Δ p) f f := by
  have wf := hf.window
  have h1 (y : Space) (hy : q y ≠ 0) : S (fun x => (Δ p) (x - y)) (Δ r) f f =
      S (fun x => (Δ r) (x - -y)) (Δ p) f f := by
    have hy' := hq.inside y hy
    have := hm _ _ (hp.shift (a := y) (s := 1/16) (by linarith))
      (hr.mono (by norm_num) : Core (1/16) r) (-y) (by rw [norm_neg]; linarith)
    simp only [sub_neg_eq_add,add_sub_cancel_right] at this
    rw [← laplace_shift hp.smooth,← this,hS.swap,← laplace_shift hr.smooth]
    simp only [sub_neg_eq_add]
  rw [laplace_blend hq.smooth hp.smooth,form_blend hS hq.smooth hp.smooth.laplacian
    hr.smooth.laplacian.window wf wf]
  have h2 : ∫ y, q y * S (fun x => (Δ p) (x - y)) (Δ r) f f =
      ∫ y, q y * S (fun x => (Δ r) (x - y)) (Δ p) f f := by
    refine Eq.trans ?_ (integral_neg_eq_self
      (fun y : Space => q y * S (fun x => (Δ r) (x - y)) (Δ p) f f) volume)
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [he]
    by_cases hy : q y = 0
    · rw [hy,zero_mul,zero_mul]
    · rw [h1 y hy]
  rw [h2,← form_blend hS hq.smooth hr.smooth.laplacian hp.smooth.laplacian.window wf wf,
    ← laplace_blend hq.smooth hr.smooth,blend_comm,laplace_blend hr.smooth hq.smooth,
    form_blend hS hr.smooth hq.smooth.laplacian hp.smooth.laplacian.window wf wf]

/-- A dilated bump concentrates at the origin. -/
theorem concentrate (hr : Core 1 r) {K : Space → ℝ} (hK : Continuous K) :
    Tendsto (fun n : ℕ => 8^n * ∫ y, zoom n r y * K y) atTop (𝓝 (K 0 * ∫ y, r y)) := by
  have h1 (n : ℕ) : 8^n * ∫ y, zoom n r y * K y = ∫ y, r y * K (((2:ℝ)^n)⁻¹ • y) := by
    have h2 := Measure.integral_comp_smul (volume : Measure Space)
      (fun y => r y * K (((2:ℝ)^n)⁻¹ • y)) ((2:ℝ)^n)
    have h3 (y : Space) : ((2:ℝ)^n)⁻¹ • (2:ℝ)^n • y = y := inv_smul_smul₀ (by positivity) y
    simp only [h3,finrank_euclideanSpace_fin,smul_eq_mul] at h2
    simp only [zoom,sub_zero]
    rw [h2,abs_of_pos (by positivity),← pow_mul,mul_comm n 3,pow_mul,← mul_assoc]
    norm_num
  simp only [h1]
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Space) 1).exists_bound_of_continuousOn hK.continuousOn
  have h4 : K 0 * ∫ y, r y = ∫ y, r y * K 0 := by rw [integral_mul_const,mul_comm]
  rw [h4]
  have cr := hr.smooth.smooth.continuous
  refine tendsto_integral_of_dominated_convergence (fun y => |r y| * M) (fun n => ?_) ?_
    (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · exact (cr.mul (hK.comp (continuous_const_smul _))).aestronglyMeasurable
  · exact ((cr.integrable_of_hasCompactSupport hr.smooth.compact).abs).mul_const M
  · rw [norm_mul,Real.norm_eq_abs]
    by_cases hy : r y = 0
    · rw [hy,abs_zero,zero_mul,zero_mul]
    · refine mul_le_mul_of_nonneg_left (hM _ (mem_closedBall_zero_iff.mpr ?_)) (abs_nonneg _)
      rw [norm_smul,norm_inv,norm_pow,Real.norm_two]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).trans (hr.inside y hy)
  · refine Tendsto.const_mul _ ((hK.tendsto 0).comp ?_)
    have : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹ • y) atTop (𝓝 ((0:ℝ) • y)) := by
      refine Tendsto.smul_const ?_ y
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    rwa [zero_smul] at this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
