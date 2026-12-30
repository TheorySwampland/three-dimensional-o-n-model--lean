module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the last hole the undifferentiated scalar is still evaluated
through a wall. Only the contact correction pairs with the magnetic
point in the full background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Real Set Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {ν : State} {B C a r b d x M : ℝ}

def Short.scalar (P : Pricing ν B) (T : Rate ν) (C : ℝ) := P.A * (64^4*C*T.margin^4)

namespace Frame

variable {F : Frame} {T : Rate F.ν} {P : Pricing F.ν B}
    {f : Point 2 → ℝ} {z : Site} {Y : Observable}

theorem Transition.scalar_price (p : F.Transition T b b C a r x) (hd : T.margin*b = d) :
    prediction F.A (Count.inner (exp F.t) b) ≤ 64^4*C*T.margin^4 * (a*d^(-(3+r))) := by
  have hb := p.prepared.radius.1
  have h₁ := p.cost
  have h₂ := p.size
  have hm := T.margin_ge
  have h₃ : 0 < T.margin := by linarith only [hm]
  have hd' : 0 < d := hd ▸ mul_pos h₃ hb
  have he : b^(-(3+r)) = T.margin^(3+r) * d^(-(3+r)) := by
    rw [← hd,mul_rpow h₃.le hb.le,rpow_neg h₃.le]
    exact (mul_inv_cancel_left₀ (rpow_pos_of_pos h₃ _).ne' _).symm
  have hq : T.margin^(3+r) ≤ T.margin^4 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith only [hm])
      (by push_cast; linarith only [p.power.2])
  calc
    _ ≤ 64^4*C*a*b^(-r)/b^3 := by
      rw [le_div_iff₀ (pow_pos hb _),mul_comm]
      exact p.prepared.price
    _ = 64^4*C*a*b^(-(3+r)) := by
      rw [show -(3+r) = -r-3 by ring,rpow_sub hb]
      norm_num
      ring
    _ = 64^4*C*T.margin^(3+r) * (a*d^(-(3+r))) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity))
      (by positivity)

theorem Transition.terminal (p : F.Transition T b b C a r x) (hl : F.Ready P b)
    (hd : T.margin*b = d) (hs : 8*d ≤ 1) (hf : PositiveSource f B)
    (ho : F.Clear d z Y M) (ω : Point 2 → ℝ) :
    |F.mean f (F.insert b z f ω * Y)| ≤
      (Short.scalar P T C * (a*d^(-(3+r))) +
        B * P.magnetic * |F.correction b z ω| * d^(-(3/4:ℝ))) * M := by
  have hb : b ≤ d := (le_mul_of_one_le_left hl.positive.le
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  have he := hl.segment le_rfl le_rfl hl.small
  have ht := he.terminal P.free P.wall hf p.prepared.scalar.bounded
    p.prepared.inner_scalar (ho.mono hb)
  have h₁ := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p.scalar_price hd) P.wall.pos.le) ho.nonneg)
  have h₂ := (hl.extend hb hs).magnetic hf ho
  have h₃ := (hf.range 0).1.trans (hf.range 0).2
  rw [insert_read hl.smooth p.prepared.scalar.bounded hf ho.bounded,add_mul]
  refine (abs_sub _ _).trans (add_le_add (h₁.trans_eq ?_) ?_)
  · unfold Short.scalar
    ring
  rw [abs_mul,abs_mul,abs_of_nonneg (hf.range _).1]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hf.range _).2 (abs_nonneg _))
    h₂ (abs_nonneg _) (mul_nonneg (abs_nonneg _) h₃)).trans_eq (by ring)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
