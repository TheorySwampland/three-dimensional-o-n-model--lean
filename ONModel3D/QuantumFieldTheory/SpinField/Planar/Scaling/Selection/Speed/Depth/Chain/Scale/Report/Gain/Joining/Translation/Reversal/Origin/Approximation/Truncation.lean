module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Approximation.Axis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A summable diagonal with geometrically bounded coefficients can be truncated in the physical parameter, even when the coefficient functions themselves vary with that parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Approximation

open Finset Filter
open scoped Classical Topology

variable {k l n : ℕ} {f g h : ℝ → ℝ} {C : ℝ}

variable {u : ℝ → ℕ → ℝ} {B : ℝ}

theorem tends_small (B : ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ * B ≤ 1/2 := by
  have ht : Tendsto (fun t : ℝ => ‖t‖ * B) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using
      (((continuous_norm.tendsto (0:ℝ)).mul_const B).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ)))
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => le_of_lt h

theorem truncation (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, HasSum (u t) (f t))
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ n, ‖u t n‖ ≤ C * (‖t‖ * B)^n) :
    Agrees k f (fun t => ∑ n ∈ range (k+1), u t n) := by
  refine ⟨C * B^(k+1) * 2,by positivity,?_⟩
  filter_upwards [h,hu,tends_small B] with t ht he hs
  rw [← hasSum_nat_add_iff' (k+1)] at ht
  have hg := hasSum_geometric_two.mul_left (C * (‖t‖ * B)^(k+1))
  refine (ht.norm_le_of_bounded hg ?_).trans_eq (by rw [mul_pow]; ring)
  intro j
  refine (he _).trans ?_
  rw [pow_add,mul_comm ((‖t‖ * B)^j),← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hB) hs j) (by positivity)

theorem envelope (hC : 0 ≤ C) (d n : ℕ) (t : ℝ) :
    ((n:ℝ)+1) * (|t|^n * C^(2*d+n)) ≤ C^(2*d) * (‖t‖ * (2*C))^n := by
  have he : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow,mul_pow,Real.norm_eq_abs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Approximation
end
