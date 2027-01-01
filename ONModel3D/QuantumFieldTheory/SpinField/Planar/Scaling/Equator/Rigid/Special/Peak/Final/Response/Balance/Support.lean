module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve six extra copies of the inverse power when screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open QFTInfra.Foundation (Point)
open scoped ContDiff

namespace Balance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} {A B C D K L P R α β ε t z ρ : ℝ} {f : E → ℝ}


theorem shield (h : Samples k E A) (ha : 1 ≤ A) (hb : 0 ≤ B)
    (q : Choice C ε P t k) {b y : ℝ} (hu : 0 ≤ b) (hy : 0 ≤ y)
    (hf : ContDiff ℝ ∞ f)
    (hl : Polar.Small f (B*exp (C*b-7*y)))
    (hv : Polar.High k f (B*exp (P*b)))
    (hn : n ≤ 6) (v : Fin n → E) (hw : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n f 0 v| ≤ 2*A*B*exp ((C+P)*b-y) := by
  have hh : (7:ℝ) ≤ k := by exact_mod_cast q.width
  exact combine h ha hb (neg_nonpos.mpr hy)
    (by linarith only [mul_nonneg (zero_le_one.trans q.cost) hu])
    (by linarith only [mul_le_mul_of_nonneg_right hh hy,
      mul_nonneg (zero_le_one.trans q.large) hu])
    hf hl hv hn v hw

def profile (ρ : ℝ) (c x : Point 2) :=
  -log ρ + log (depth c) + log (depth x)

omit [NormedSpace ℝ E] in
theorem small_mono (h : Polar.Small f A) (ht : A ≤ B) : Polar.Small f B :=
  fun _ hx => (h _ hx).trans ht

theorem high_mono (h : Polar.High k f A) (ht : A ≤ B) : Polar.High k f B :=
  fun _ hx _ hv => (h _ hx _ hv).trans ht

theorem shield_price (h : Samples k E A) (ha : 1 ≤ A) (hb : 0 ≤ B)
    (q : Choice C ε P t k) (c x : Point 2) (hL : 1 ≤ L)
    (hf : ContDiff ℝ ∞ f)
    (hl : Polar.Small f (B*(depth c*depth x)^C/min (depth x) L^(7*m)))
    (hv : Polar.High k f (B*exp (P*profile 1 c x)))
    (hn : n ≤ 6) (v : Fin n → E) (hw : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n f 0 v| ≤ 2*A*B*(depth c*depth x)^(C+P)/min (depth x) L^m := by
  have hx := depth_pos x
  have hc := depth_pos c
  have hu := one_le_mul_of_one_le_of_one_le (depth_one c) (depth_one x)
  have hz : 1 ≤ min (depth x) L := le_min (depth_one x) hL
  have hz' := zero_lt_one.trans_le hz
  have he : profile 1 c x = log (depth c*depth x) := by
    rw [profile,log_one,neg_zero,zero_add,log_mul hc.ne' hx.ne']
  rw [he] at hv
  rw [rpow_def_of_pos (mul_pos hc hx),mul_comm _ C,div_eq_mul_inv,mul_assoc,← exp_log hz',
    ← exp_natCast_mul,← exp_neg,← exp_add] at hl
  push_cast at hl
  rw [show _ = _ from show C * log (depth c * depth x) + -(7 * (m:ℝ) * log (min (depth x) L)) =
    C * log (depth c * depth x) - 7 * ((m:ℝ) * log (min (depth x) L)) by ring] at hl
  have hs := shield h ha hb q (log_nonneg hu)
    (mul_nonneg (Nat.cast_nonneg m) (log_nonneg hz)) hf hl hv hn v hw
  rw [exp_sub,exp_natCast_mul,exp_log hz',mul_comm (C+P),← rpow_def_of_pos (mul_pos hc hx),
    ← mul_div_assoc] at hs
  exact hs

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
