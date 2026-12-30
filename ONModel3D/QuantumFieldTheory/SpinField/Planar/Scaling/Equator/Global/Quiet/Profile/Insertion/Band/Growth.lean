module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The growth of both terms of the magnetic band estimate is at
most the first power of the inverse radius. The margin ensures that
the single-leg estimate already applies at the initial wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Rate

open Real
open Equator.Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} (T : Rate ν) {C a u r w x B e t : ℝ}

def margin := 4096*(T.E.c:ℝ)

theorem margin_ge : 2 ≤ T.margin := by
  have he : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
  unfold margin
  linarith only [he]

theorem margin_mul (hu : 0 ≤ u) : 2*u ≤ T.margin*u :=
  mul_le_mul_of_nonneg_right T.margin_ge hu

theorem margin_eq (u : ℝ) : T.margin*u/64 = 64*(T.E.c:ℝ)*u := by unfold margin; ring

theorem bandPrice_nonneg (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 < u)
    (hw : 0 < w) (hB : 0 ≤ B) (he : 0 ≤ e) : 0 ≤ T.bandPrice C a r u w x B e := by
  have hK := T.positive
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  unfold bandPrice price trace noise
  positivity

theorem bandPrice_scale (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 < u)
    (hw : 0 < w) (hB : 0 ≤ B) (he : 0 ≤ e) (ht : 1 ≤ t) :
    T.bandPrice C a r u (w/t) x B e ≤ T.bandPrice C a r u w x B e * t := by
  have ht' := zero_lt_one.trans_le ht
  have hK := T.positive
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ : 0 ≤ T.trace C := by unfold trace; positivity
  have h₄ : 0 ≤ T.noise C := by unfold noise; positivity
  let g := T.K * T.trace C * 128^T.E.α * a * u^(-r) * w^(-T.β) * (u/w)^T.E.α
  let b := T.K * T.E.B * T.noise C * exp (-(x/4))
  let c := (1+T.E.B) * T.trace C * T.K * a * u^(-r) * w^(-T.β) * e
  have hg : 0 ≤ g := by unfold g; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hg' : t^(T.β+T.E.α) ≤ t := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht
      (by linarith only [T.power.2,T.E.test.small] : T.β+T.E.α ≤ 1)
  have hc' : t^T.β ≤ t := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht
      (by linarith only [T.power.2] : T.β ≤ 1)
  calc
    _ = B * (g * t^(T.β+T.E.α) + b) + c*t^T.β := by
      unfold bandPrice price g b c
      rw [div_rpow hw.le ht'.le,rpow_neg ht'.le,div_inv_eq_mul,div_div_eq_mul_div,
        mul_comm u t,mul_div_assoc,mul_rpow ht'.le (by positivity),rpow_add ht']
      ring
    _ ≤ B * (g*t + b*t) + c*t :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hg' hg) (le_mul_of_one_le_right hb ht)) hB)
        (mul_le_mul_of_nonneg_left hc' hc)
    _ = _ := by unfold bandPrice price g b c; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Rate
end
