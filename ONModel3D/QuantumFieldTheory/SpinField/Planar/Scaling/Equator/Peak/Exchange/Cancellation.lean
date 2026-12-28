module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Mask
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The derivative of the lower cutoff annihilates the two affine
terms of the primitive, even after moving the lower radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Filter Real Set MeasureTheory
open scoped Topology

theorem compact_integrable {a b : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hs : ∀ s, f s ≠ 0 → s ∈ Icc a b) : IntegrableOn f (Ioi 0) :=
  ((integrableOn_iff_integrable_of_support_subset (fun s hs' => hs s hs')).mp
    hc.integrableOn_Icc).integrableOn

theorem integrable_moment (w : Cutoff) (x p : ℝ) :
    IntegrableOn (fun s => deriv (left w x) s * s ^ p) (Ioi 0) := by
  apply compact_integrable _ (fun _ hs => left_deriv w (left_ne_zero_of_mul hs))
  exact (left_smooth w x).continuous_deriv_one.continuousOn.mul
    (continuousOn_id.rpow_const fun _ hs => Or.inl ((exp_pos _).trans_le hs.1).ne')

/-- Differentiate the Mellin moment of the mask by integration by
parts. Vanishing of the original moment is used exactly once. -/
theorem zero_moment (w : Cutoff) (x : ℝ) {p : ℝ} (hp : p < 0)
    (hz : moment w.w (p - 1) = 0) :
    (∫ s in Ioi (0 : ℝ), deriv (left w x) s * s ^ p) = 0 := by
  let u := left w x
  let v (s : ℝ) := s ^ p
  let v' (s : ℝ) := p * s ^ (p - 1)
  have hu (s : ℝ) (_ : s ∈ Ioi (0 : ℝ)) : HasDerivAt u (deriv u s) s :=
    ((left_smooth w x).differentiable (by simp) s).hasDerivAt
  have hv (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt v (v' s) s :=
    hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))
  have hi : IntegrableOn (u * v') (Ioi 0) := by
    have hh := w.integrable (exp_pos (-x)) (show p - 1 < -1 by linarith only [hp])
    simpa only [IntegrableOn, u, left, v', Pi.mul_def, mul_left_comm _ p] using hh.const_mul p
  have h₀ : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (exp_pos (-x)))] with s hs
    rw [Pi.mul_apply, show u s = 0 from left_off w (le_of_lt hs), zero_mul]
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    have hv' : Tendsto v atTop (𝓝 0) := by
      simpa only [v, neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp)
    refine hv'.congr' ?_
    filter_upwards [eventually_ge_atTop (4 * exp (-x))] with s hs
    rw [Pi.mul_apply, show u s = 1 from left_on w hs, one_mul]
  have he := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hi (integrable_moment w x p) h₀ hinf
  have hzero : (∫ s in Ioi (0 : ℝ), u s * v' s) = 0 := by
    unfold u v' left
    simp_rw [mul_left_comm _ p, integral_const_mul]
    change p * moment (dilate (exp (-x)) w.w) (p - 1) = 0
    rw [moment_dilate _ _ (exp_pos _), hz, mul_zero, mul_zero]
  rw [hzero, sub_self, zero_sub] at he
  exact neg_eq_zero.mp he.symm

def edge (u f : ℝ → ℝ) (s : ℝ) : ℝ := deriv u s * (f s * s ^ (-(3 / 2) : ℝ))

theorem affine (w : Cutoff) (x a b : ℝ) :
    IntegrableOn (edge (left w x) (fun s => a + b * s)) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), edge (left w x) (fun t => a + b * t) s) = 0 := by
  let f (p s : ℝ) := deriv (left w x) s * s ^ p
  have hi := (integrable_moment w x (-(3 / 2))).const_mul a
  have hj := (integrable_moment w x (-(1 / 2))).const_mul b
  have he : edge (left w x) (fun s => a + b * s) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s => a * f (-(3 / 2)) s + b * f (-(1 / 2)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hp : s ^ (-(1 / 2) : ℝ) = s ^ (-(3 / 2) : ℝ) * s := by
      rw [← Real.rpow_add_one (ne_of_gt hs), show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
    dsimp only [edge, f]
    rw [hp]
    ring
  refine ⟨(hi.add hj).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi hj, integral_const_mul, integral_const_mul]
  rw [zero_moment w x (by norm_num) (by
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num, w.constant]),
    zero_moment w x (by norm_num) (by
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, w.linear]), mul_zero, mul_zero, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
