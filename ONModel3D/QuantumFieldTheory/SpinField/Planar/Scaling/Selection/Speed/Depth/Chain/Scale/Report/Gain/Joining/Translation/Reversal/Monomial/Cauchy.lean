module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Use the complex Taylor coefficient directly, including for marked observables without a reality condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Filter Metric
open scoped Topology
variable {f : ℂ → ℂ} {s r B : ℝ} {k i : ℕ}

theorem coefficient_norm (hf : AnalyticOnNhd ℂ f (ball 0 s)) (hr : 0 < r) (hs : r < s)
    (h : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ B) (i : ℕ) : ‖coeff f i‖ ≤ B/r^i := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr
    (hf.differentiableOn.diffContOnCl_ball (closedBall_subset_ball hs)) h
  rw [coeff,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹)).trans_eq ?_
  have hi : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp

theorem coefficient_zero (hs : 0 < s) (hf : AnalyticOnNhd ℂ f (ball 0 s))
    (h : ∀ z ∈ ball (0:ℂ) s, ‖f z‖ ≤ B * ‖z‖^k)
    (hi : i < k) : coeff f i = 0 := by
  have he : Tendsto (fun r : ℝ => B*r^(k-i)) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).pow (k-i)).const_mul B
    simpa only [id_eq,zero_pow (Nat.sub_pos_of_lt hi).ne',mul_zero] using ht
  refine norm_le_zero_iff.mp (ge_of_tendsto he ?_)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds]
    with r h₀ hr
  have hp : 0 < r := h₀
  rw [pow_sub₀ _ hp.ne' hi.le,← div_eq_mul_inv,← mul_div_assoc]
  refine coefficient_norm hf hp hr (fun z hz => ?_) _
  exact (h z (sphere_subset_ball hr hz)).trans_eq (by
    rw [show ‖z‖ = r by simpa only [mem_sphere,dist_zero_right] using hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
