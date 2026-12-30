module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduce the actual annular estimate to one radius power.
Only one linear factor of the source oscillation enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short

open Real
open Equator.Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {B C a r x u d σ K H E : ℝ} {T : Rate ν}

def contact (T : Rate ν) (C : ℝ) :=
  T.K*T.trace C*128^T.E.α*64^T.β*64^T.E.α + T.K*T.E.B*T.noise C

def band (T : Rate ν) (C B K H : ℝ) :=
  B*contact T C + (1+T.E.B)*T.trace C*T.K*64^T.β*(H+4*B*K)

private theorem wall_unit (T : Rate ν) (hd : 0 < d) :
    (d/64)^(-T.β) = 64^T.β * d^(-T.β) := by
  rw [div_rpow hd.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 64),
    div_inv_eq_mul,mul_comm]

theorem Radii.contact_le (h : Radii T u d σ) (hC : 0 ≤ C) (ha : 0 ≤ a) :
    T.price C a r u (d/64) x ≤ contact T C * power T a r x u d σ := by
  have h₀ := h.pos
  have hd := h.last
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := T.positive
  have h₄ : 0 ≤ T.trace C := by unfold Rate.trace; positivity
  have h₅ : 0 ≤ T.noise C := by unfold Rate.noise; positivity
  have he : (u/(d/64))^T.E.α = 64^T.E.α * (u/d)^T.E.α := by
    rw [div_div_eq_mul_div,mul_comm u (64:ℝ),mul_div_assoc,mul_rpow (by norm_num) (by positivity)]
  have hg := rpow_le_rpow_of_exponent_ge (div_pos h₀ hd) ((div_le_one hd).mpr h.room) h.gain
  have hq : a*u^(-r)*d^(-T.β)*(u/d)^T.E.α ≤ power T a r x u d σ :=
    (mul_le_mul_of_nonneg_left hg (by positivity)).trans (le_add_of_nonneg_right (exp_pos _).le)
  have hn : exp (-(x/4)) ≤ power T a r x u d σ := le_add_of_nonneg_left (by positivity)
  rw [Rate.price,wall_unit T hd,he,contact,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hq (by positivity))

theorem Radii.loss_le {F : Frame} (h : Radii T u d σ) (hl : 1 ≤ F.ρ*exp F.t)
    (hs : F.ρ ≤ u^2) (hB : 0 ≤ B) (hK : 0 < K) (hH : 0 ≤ H) (he : E ≤ H*u^σ) :
    F.loss u B K E ≤ (H+4*B*K)*(u/d)^σ := by
  have hu := h.pos
  have hm : exp (-F.t) ≤ F.ρ := by rwa [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have ht : F.ρ + exp (-F.t) ≤ 2*u^2 := by linarith only [hm,hs]
  rw [Frame.loss,add_mul]
  refine add_le_add (he.trans (mul_le_mul_of_nonneg_left (h.factor le_rfl) hH)) ?_
  have h₁ : u ≤ (u/d)^σ := by
    simpa only [rpow_one] using h.factor (p := 1) (by linarith only [h.small])
  calc
    _ ≤ B*(2*(K/u)*(2*u^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (by positivity)) hB
    _ = 4*B*K*u := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem Radii.band_le {F : Frame} (h : Radii T u d σ) (hl : 1 ≤ F.ρ*exp F.t)
    (hs : F.ρ ≤ u^2) (hB : 0 ≤ B) (hK : 0 < K) (hH : 0 ≤ H) (he : E ≤ H*u^σ)
    (hC : 0 ≤ C) (ha : 0 ≤ a) :
    T.bandPrice C a r u (d/64) x B (F.loss u B K E) ≤ band T C B K H * power T a r x u d σ := by
  have hu := h.pos
  have hd := h.last
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := T.positive
  have h₄ : 0 ≤ T.trace C := by unfold Rate.trace; positivity
  rw [Rate.bandPrice,band,add_mul (B*contact T C),mul_assoc B (contact T C)]
  refine add_le_add (mul_le_mul_of_nonneg_left (h.contact_le hC ha) hB) ?_
  have hh := h.loss_le hl hs hB hK hH he
  rw [wall_unit T hd]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  have hq : a*u^(-r)*d^(-T.β)*(u/d)^σ ≤ power T a r x u d σ :=
    le_add_of_nonneg_right (exp_pos _).le
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hq (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short
end
