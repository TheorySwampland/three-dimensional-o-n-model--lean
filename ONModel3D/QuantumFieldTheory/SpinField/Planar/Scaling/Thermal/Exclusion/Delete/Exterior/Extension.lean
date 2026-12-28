module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Decay
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! One additional derivative gives a Lipschitz extension in the
inverse radial coordinate and a first-order error at infinity.
The limit is taken along the same ray as the preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Set
open Radial (Growth inverted jet)
open scoped NNReal

variable {M a : ℝ} {n : ℕ} {F : ℝ → ℝ}

theorem Radial.Growth.differentiate (h : Growth F a d M (n + 1)) :
    Growth (deriv F) a d M n := by
  constructor
  · intro x hx
    exact (h.smooth x hx).derivWithin (by norm_cast)
  · intro k hk x hx
    rw [← iteratedDeriv_succ']
    exact h.bound _ (Nat.succ_le_succ hk) x hx

theorem Radial.Growth.extend (h : Growth F a d M (n + 1)) (ha : 0 < a)
    (ha' : a ≤ 1) (hm : 0 < M) (hn : d ≤ n) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn F g (Ioo 0 a) ∧
      ∀ x ∈ Ioo 0 a, |F x - g 0| ≤ Radial.cost a d M n * x := by
  let K : ℝ≥0 := ⟨Radial.cost a d M n,(Radial.cost_pos ha hm _ _).le⟩
  have hd (x : ℝ) (hx : x ∈ Ioo 0 a) : DifferentiableAt ℝ F x :=
    (h.smooth x ⟨hx.1,hx.2.le⟩).differentiableAt (by norm_cast)
  have hb (x : ℝ) (hx : x ∈ Ioo 0 a) : ‖deriv F x‖₊ ≤ K := by
    change ‖deriv F x‖ ≤ Radial.cost a d M n
    rw [Real.norm_eq_abs]
    exact h.differentiate.bounded ha' hm.le hn hx.1 hx.2
  obtain ⟨g,hg,he⟩ :=
    ((convex_Ioo (0 : ℝ) a).lipschitzOnWith_of_nnNorm_deriv_le hd hb).extend_real
  refine ⟨g,hg.continuous,he,fun x hx => ?_⟩
  have hu := hg.dist_le_mul x 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hx.1,← he hx] at hu
  exact hu

theorem asymptotic (ha : 0 < a) (ha' : a ≤ 1) (hm : 0 < M) (hn : d ≤ n)
    (hs : 0 < s) (h : Growth (inverted d (scaled s d F)) a d M (n + 1)) :
    ∃ b : ℝ, Tendsto (fun y : ℝ => y ^ (2 * d) * F y) atTop (𝓝 b) ∧
      ∀ y : ℝ, a⁻¹ * s < y →
        |y ^ (2 * d) * F y - b| ≤ Radial.cost a d M n * s ^ (d + 1) * y⁻¹ := by
  obtain ⟨g,hg,he,hg'⟩ := h.extend ha ha' hm hn
  have hp (y : ℝ) (hy : a⁻¹ * s < y) : 0 < y :=
    (mul_pos (inv_pos.mpr ha) hs).trans hy
  have hi (y : ℝ) (hy : a⁻¹ * s < y) : s / y ∈ Ioo 0 a :=
    ⟨div_pos hs (hp y hy),(div_lt_iff₀ (hp y hy)).mpr ((inv_mul_lt_iff₀ ha).mp hy)⟩
  have ht : Tendsto (fun y : ℝ => s / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨s ^ d * g 0,(((hg.tendsto 0).comp ht).const_mul _).congr' ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_gt_atTop (a⁻¹ * s)] with y hy
    exact (congrArg (s ^ d * ·) (he (hi y hy)).symm).trans (rescale F d hs (hp y hy))
  · rw [← rescale F d hs (hp y hy),← mul_sub,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs _)]
    refine (mul_le_mul_of_nonneg_left (hg' _ (hi y hy))
      (Real.rpow_pos_of_pos hs _).le).trans_eq ?_
    rw [Real.rpow_add_one hs.ne',div_eq_mul_inv]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
