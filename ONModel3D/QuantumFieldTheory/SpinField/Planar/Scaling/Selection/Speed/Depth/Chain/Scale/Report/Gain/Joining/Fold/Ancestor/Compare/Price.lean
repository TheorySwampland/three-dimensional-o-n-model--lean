module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose the truncation level after fixing both exponential moment prices. Only finitely many lower orders need the resulting stronger precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Filter Meet Real
variable {l : Filter ℕ} {a : ℕ → ℝ} {H D L t : ℝ}

theorem side_budget (hD : 0 ≤ D) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    2*(exp (D*L)+exp (D*L)) + (exp (H*L)*1*exp (H*L))^4 ≤
      5*exp ((D + 8*H)*L) := by
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show D ≤ D + 8*H by linarith) hL)
  have h₂ : (exp (H*L)*1*exp (H*L))^4 ≤ exp ((D + 8*H)*L) := by
    rw [mul_one,← exp_add,← exp_natCast_mul,exp_le_exp]
    push_cast
    nlinarith [mul_nonneg hD hL]
  linarith only [h₁,h₂]

theorem suppress (ha : PositiveScale l a) (D : ℝ) :
    ∃ b : ℕ, ∀ᶠ s in l, exp (D*window a s) * a s^b ≤ 1 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2*D)
  refine ⟨b,?_⟩
  filter_upwards [ha.pos,ha.window_top.eventually_ge_atTop 2] with s hp hl
  have hz : a s^b = exp ((b:ℝ)*log (a s)) := by
    rw [exp_natCast_mul,exp_log hp]
  rw [hz,← exp_add,exp_le_one_iff]
  have h₁ := mul_le_mul_of_nonneg_right hb.le (by linarith : 0 ≤ window a s)
  have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)
  unfold window at *
  linarith only [h₁,h₂]

theorem absorb_loss {x y T : ℝ} (k : ℕ) (hx : 0 < x) (ht : 0 < T)
    (hy : T*y ≤ 1) (he : 2*(D+D) + (H*1*H)^4 ≤ 5*T) :
    (x+x) + loss k (T/x) (x*x*y) (2*(D+D)) (H*1*H) ≤ (2+6*k)*x := by
  have h₁ : T/x * (x*x*y) ≤ x := by
    calc
      _ = x * (T*y) := by field_simp
      _ ≤ x := mul_le_of_le_one_right hx.le hy
  have h₂ : (T/x)⁻¹ * (2*(D+D) + (H*1*H)^4) ≤ 5*x := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (T/x)⁻¹)).trans_eq ?_
    field_simp
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg (α := ℝ) k)]

theorem width_price (ha : PositiveScale l a) (k M : ℕ) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ b : ℕ, ∀ᶠ s in l, ∃ R > (0:ℝ),
      let Z := exp (D*window a s)
      let W := exp (H*window a s)
      (a s^(M+1)+a s^(M+1)) + loss k R (a s^b) (2*(Z+Z)) (W*1*W) ≤ a s^M := by
  obtain ⟨b,hb⟩ := suppress ha (D+8*H)
  refine ⟨M+1+(M+1)+b,?_⟩
  have h := ha.zero.const_mul ((2:ℝ)+6*k)
  rw [mul_zero] at h
  filter_upwards [ha.pos,ha.large,hb,h.eventually_le_const zero_lt_one] with s hp hl hs hy
  refine ⟨exp ((D+8*H)*window a s)/a s^(M+1),by positivity,?_⟩
  intro Z W
  rw [pow_add (a s) (M+1+(M+1)) b,pow_add (a s) (M+1) (M+1)]
  refine (absorb_loss k (pow_pos hp (M+1)) (exp_pos _) hs
    (side_budget hD hH (zero_le_one.trans hl))).trans ?_
  rw [pow_succ, mul_comm (a s^M),← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hp.le _) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
