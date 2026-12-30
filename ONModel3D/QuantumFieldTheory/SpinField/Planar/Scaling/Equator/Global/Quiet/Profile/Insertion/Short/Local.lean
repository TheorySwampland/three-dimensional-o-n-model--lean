module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic source cost and the magnetic displacement cost
are controlled by the same power as the contact subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short

open Real Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {F : Frame} {B C a r u v x d σ : ℝ} {T : Rate F.ν}

def quadratic (P : Pricing ν B) (T : Rate ν) (C : ℝ) :=
  2 * P.A * expense (8*T.margin)^2 * P.C * 64^4 * C

def displacement (P : Pricing ν B) (T : Rate ν) (C : ℝ) :=
  B * P.magnetic * (T.margin^(3/2:ℝ)+1) * (T.trace C + T.noise C)

private theorem expense_sq (T : Rate ν) (hu : 0 < u) :
    expense (8*(T.margin*u))^2 = expense (8*T.margin)^2 * (u^3*u^(3/2:ℝ)) := by
  have ht : 0 < T.margin := by linarith only [T.margin_ge]
  rw [← mul_assoc,expense,expense,mul_rpow (by positivity) hu.le,mul_pow]
  congr 1
  rw [← rpow_mul_natCast hu.le,← rpow_natCast u 3,← rpow_add hu]
  norm_num

theorem quadratic_le (p : F.Transition T u v C a r x) (h : Radii T u d σ) (P : Pricing F.ν B) :
    2 * P.A * prediction F.A (Count.inner (exp F.t) u) *
      (expense (8*(T.margin*u))^2 * P.C) ≤ quadratic P T C * power T a r x u d σ := by
  have hA := P.wall.pos
  have hC := P.field.positive
  have h₁ := p.cost
  have h₂ := p.size
  have hu := h.pos
  have he := p.prepared.price
  let J := 2*P.A*expense (8*T.margin)^2*P.C
  have hj : 0 ≤ J := by unfold J; positivity
  have hb := h.factor (p := 3/2) (by linarith only [h.small])
  calc
    _ = J * ((u^3 * prediction F.A (Count.inner (exp F.t) u)) * u^(3/2:ℝ)) := by
      rw [expense_sq T hu]
      unfold J
      ring
    _ ≤ J * ((64^4*C*a*u^(-r)) * (u/d)^σ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he hb (by positivity) (by positivity)) hj
    _ = quadratic P T C * (a*u^(-r)*(u/d)^σ) := by unfold quadratic J; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.base h₂) (by unfold quadratic; positivity)

theorem displacement_le (p : F.Transition T u v C a r x) (h : Radii T u d σ)
    (P : Pricing F.ν B) (hB : 0 ≤ B) (hs : F.ρ ≤ u^2) (hx : 0 ≤ x) :
    B * (T.trace C * a * u^(-r) + T.noise C * exp (-x)) *
      (P.magnetic * ((T.margin*u)^(3/2:ℝ) +
        F.ρ/(T.margin*u)*(T.margin*u)^(-(3/4:ℝ)))) ≤
      displacement P T C * power T a r x u d σ := by
  have hk := P.magnetic_pos
  have hT := T.E.positive
  have hV := Count.volumeCost_pos
  have hC := p.cost
  have h₁ : 0 ≤ T.trace C := by unfold Rate.trace; positivity
  have h₂ : 0 ≤ T.noise C := by unfold Rate.noise; positivity
  have ha := p.size
  have hu := h.pos
  have hm : 0 < T.margin := by linarith only [T.margin_ge]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.shift hs) hk.le)
    (by positivity : 0 ≤ B * (T.trace C*a*u^(-r) + T.noise C*exp (-x)))).trans ?_
  let J := B*P.magnetic*(T.margin^(3/2:ℝ)+1)
  have hj : 0 ≤ J := by unfold J; positivity
  have he := add_le_add
    (mul_le_mul_of_nonneg_left (h.base (r := r) (x := x) ha) h₁)
    (mul_le_mul_of_nonneg_left (h.noise (r := r) ha hx) h₂)
  rw [← add_mul] at he
  unfold displacement
  rw [mul_assoc _ (T.trace C + T.noise C)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short
end
