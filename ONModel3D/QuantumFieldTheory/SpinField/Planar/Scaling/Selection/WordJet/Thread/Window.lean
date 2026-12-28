module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative comparison on a logarithmic window. The original
truncation order is fixed before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Asymptotics Filter Finset Real
open Meet.Sparse
open scoped Classical Topology

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {z : ∀ s, Path (H s)} {k B : ℕ}

theorem log_power (ha : Meet.PositiveScale l a) (B : ℕ)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∀ᶠ s in l, Meet.window a s ^ B * (a s ^ β) ≤ c := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop B hβ).comp_tendsto ha.window_top
  filter_upwards [ha.pos, ht.bound (div_pos hc (exp_pos β))] with s hs hu
  rw [Function.comp_apply, Function.comp_apply, Real.norm_of_nonneg (exp_pos _).le] at hu
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu)
    (Real.rpow_nonneg hs.le _)).trans_eq ?_
  rw [Real.rpow_def_of_pos hs, mul_assoc, ← exp_add, Meet.window,
    show β * (1 - log (a s)) + log (a s) * β = β by ring, div_mul_cancel₀ _ (exp_pos _).ne']

/-- Arbitrary precision for the relative full-record polynomial, with
the same exceptional event for both original laws. -/
theorem Path.relative_along (ha : Meet.PositiveScale l a)
    (hl : ∀ᶠ s in l, ((H s).length : ℝ) ≤ Meet.window a s ^ B)
    (h : ∀ R : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) (√(a s)))
    (he : ∀ J : ℕ, ∀ᶠ m in atTop, ∀ᶠ s in l, (z s).Estimates k m J (a s))
    (R : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l,
      (z s).Relative k m (a s) (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) := by
  have ht := log_power ha B (by norm_num : (0:ℝ) < 1-1/4) (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [eventually_ge_atTop (2*(R+2)), he (2*(R+1)+1)] with m hm hu
  filter_upwards [ha.pos, ha.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/256),
    ht, hl, h (R+1), hu] with s hs hs' hv hlen hc hy
  have hone : a s ≤ 1 := hs'.trans (by norm_num)
  have hτ := Real.rpow_nonneg hs.le (1-1/4:ℝ)
  have hcost := (mul_le_mul_of_nonneg_right hlen hτ).trans hv
  refine Path.precision hy hc hs hs' hτ ?_ ?_ ?_ (hm.trans (Nat.le_succ _))
  · have hsqrt := Real.sqrt_le_iff.mpr (show 0 ≤ (1/4:ℝ) ∧ a s ≤ (1/4)^2 from
      ⟨by norm_num, hs'.trans (by norm_num)⟩)
    rw [Real.sqrt_eq_rpow] at hsqrt
    exact (Real.rpow_le_rpow_of_exponent_ge hs hone (by norm_num : (1/2:ℝ) ≤ 1-1/4)).trans hsqrt
  · linarith only [hcost]
  · exact (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one hs.le hone (by norm_num : (1-1/4:ℝ) ≤ 1))
      (Nat.cast_nonneg _)).trans (hcost.trans (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
