module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Bound
import Mathlib.Tactic

/-! The Gaussian likelihood-ratio second moment is dominated by the exponential of a summable family of mode correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R M : ℕ} {S : Finset Label} {τ : Momentum → ℂ}

theorem moment_le (N : ℕ+) (hr : 0 < r) (hR : r ≤ R) (k : Label) :
    0 < moment N r R k ∧ moment N r R k ≤
      Real.exp ((Fintype.card (Index N) : ℝ) * 24 * half r k.val) := by
  have hu := half_mem hr k.val
  have hv := half_mem (hr.trans_le hR) k.val
  have h := half_le hr k.val
  have hs := spread_range hu le_rfl h
  have ht := spread_range hv (half_anti hR k.val) h
  obtain ⟨hs₁, hs₂⟩ := ratio_range h hs ht
  obtain ⟨ht₁, ht₂⟩ := ratio_range h ht hs
  have hpos := mul_pos (cost_pos hs₁) (cost_pos ht₁)
  have he : moment N r R k =
      (cost (spread (half r k.val) / spread (half R k.val)) *
        cost (spread (half R k.val) / spread (half r k.val))) ^ Fintype.card (Index N) :=
    integral_pair _ hu hv hs₁.2 ht₁.2
  rw [he, mul_assoc, Real.exp_natCast_mul,
    show 24 * half r k.val = 12 * half r k.val + 12 * half r k.val by ring, Real.exp_add]
  exact ⟨pow_pos hpos _, pow_le_pow_left₀ hpos.le
    (mul_le_mul hs₂ ht₂ (cost_pos ht₁).le (Real.exp_pos _).le) _⟩

theorem integrable_moment (N : ℕ+) (hr : 0 < r) (hR : r ≤ R) (k : Label) :
    Integrable (fun p => amplitude r k p ^ 4 / amplitude R k p ^ 2) (base N) :=
  Mehler.integrable_pos rfl (moment_le N hr hR k).1

theorem summable_half (hr : 0 < r) : Summable (fun k : Label => half r k.val) := by
  have hp : 0 < (r : ℝ) * Real.pi := by positivity
  refine ((Energy.summable_modes hp).subtype Mehler.positive).congr fun k => ?_
  rw [Function.comp_apply, half, Shape.omega]
  congr 1
  ring

theorem moment_bound (N : ℕ+) (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℕ, r ≤ R → ∀ S : Finset Label, ∏ k ∈ S, moment N r R k ≤ C := by
  let c := (Fintype.card (Index N) : ℝ) * 24
  refine ⟨Real.exp (c * ∑' k : Label, half r k.val), Real.exp_pos _, fun R hR S => ?_⟩
  calc
    _ ≤ ∏ k ∈ S, Real.exp (c * half r k.val) := prod_le_prod₀
      (fun k _ => (moment_le N hr hR k).1.le) (fun k _ => (moment_le N hr hR k).2)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        ((summable_half hr).sum_le_tsum S fun k _ => (half_mem hr k.val).1.le)
        (show 0 ≤ c by unfold c; positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
