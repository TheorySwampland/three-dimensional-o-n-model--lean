module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Critical cancellation without a factor depending on the size of the ambient torus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open Filter
open scoped Matrix.Norms.L2Operator

private theorem power_cancel {x z m a : ℝ} {r D : ℕ}
    (hx : 0 ≤ x) (hz : 0 < z) (hm : 0 ≤ m) (hr : 0 < r) (hD : 0 < D)
    (hl : (r:ℝ)*r*a - m/D ≤ Real.log z)
    (h : x ^ (2*(2*r*(2*r))) ≤
      Real.exp (2*(D:ℝ)*a - 16*m)^(r*r) * z^(2*D*(2*r*(2*r)-1))) :
    x ≤ z^D * Real.exp (-m) := by
  rcases hx.eq_or_lt with he|hx
  · rw [← he]
    positivity
  have h₁ : 0 < 2*r*(2*r) := by positivity
  have h₂ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₃ : 0 < (D:ℝ) := by exact_mod_cast hD
  have hu := Real.log_le_log (pow_pos hx _) h
  rw [Real.log_mul (pow_pos (Real.exp_pos _) _).ne' (pow_pos hz _).ne',
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp] at hu
  rw [Nat.cast_mul,Nat.cast_mul (2*D),Nat.cast_sub h₁] at hu
  push_cast at hu
  have hm' := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le h₂ h₂) hm
  have hl' := mul_le_mul_of_nonneg_left hl h₃.le
  rw [mul_sub,mul_div_cancel₀ _ h₃.ne'] at hl'
  rw [← Real.log_le_log_iff hx (by positivity),Real.log_mul (pow_pos hz _).ne'
    (Real.exp_pos _).ne',Real.log_pow,Real.log_exp]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*r by positivity)
  linarith only [hu,hl',hm,hm']

theorem area_repeat (r k l : ℕ) [NeZero r] :
    Flat.area (period (2*r) k) (period (2*r) l) =
      (r:ℝ)*r*Flat.area (period 2 k) (period 2 l) := by
  have h (a b : ℕ) [NeZero a] : (period a b).val = a*(b+1) := rfl
  simp only [Flat.area,h]
  push_cast
  ring

/-- A gain in the single small trace implies a bound on the norm of the
marked transfer at every fixed dyadic spatial enlargement. The infinite
time limit was taken before refining the angular alphabet. -/
theorem critical_local (j k l h : ℕ) {m : ℝ} (hm : 0 < m) :
    let s := 2*2^j
    ∀ᶠ n in atTop, ∀ f : Box (Fin (h+1) → Angular.Bits n) k l → ℂ,
      ‖(small f).trace‖ ≤
        Real.exp (2*((h+1:ℕ):ℝ)*Flat.area (period 2 k) (period 2 l) - 16*m) →
      ‖operator (origin s s f)‖ ≤
        ‖Flat.layer n (period s k) (period s l)‖^(h+1) * Real.exp (-m) := by
  dsimp only
  let r : ℕ := 2^j
  let b := period (2*r) k
  let d := period (2*r) l
  filter_upwards [Flat.log_norm_lower b d (show 0 < m/((h+1:ℕ):ℝ) by positivity)] with n hn f hsmall
  have hl : (r:ℝ)*r*Flat.area (period 2 k) (period 2 l) - m/((h+1:ℕ):ℝ) ≤
      Real.log ‖Flat.layer n b d‖ := by
    rw [← area_repeat]
    exact hn
  refine power_cancel (norm_nonneg _) (Flat.layer_norm_pos n b d) hm.le
    (pow_pos (by decide) j) (Nat.succ_pos h) hl ?_
  exact (local_bound j f).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsmall _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
