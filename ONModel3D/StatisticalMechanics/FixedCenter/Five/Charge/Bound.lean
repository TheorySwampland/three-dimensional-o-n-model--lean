module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Young
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Result
import Mathlib.Tactic.Positivity

/-! Constants for the one-coordinate estimates. The polynomial loss is kept
separate from all constants depending on ℓ and the graph degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Real
open Slope (ceiling one_le_ceiling lip lip_pos)

def poly (K : ℕ) : ℝ := (1 + (K:ℝ)) ^ 6

theorem poly_ge (K : ℕ) : 1 ≤ poly K :=
  one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem poly_pos (K : ℕ) : 0 < poly K := one_pos.trans_le (poly_ge _)

def multiplier (D : ℝ) : ℝ := 2097152 * ceiling D ^ 5

theorem multiplier_pos (D : ℝ) : 0 < multiplier D := by
  have := one_pos.trans_le (one_le_ceiling D)
  unfold multiplier
  positivity

theorem level_eq (D : ℝ) (K : ℕ) (a b H : ℝ) :
    Slope.level D K a b H = multiplier D * poly K * (a-b + H + exp (-K)) := rfl

/-- Simultaneous upper bounds for the ordinary, retained and removed parts. -/
structure Bound (D ℓ C : ℝ) : Prop where
  ge : 1 ≤ C
  tail : ceiling D ^ 2 ≤ C
  ordinary : (D^2 / 2) ^ ℓ ≤ C
  linear : 2 * ((D^2 / 2) ^ (ℓ-1) * (lip D + ceiling D ^ 2 * multiplier D)) ≤ C
  kept : 2 * ceiling D / (2-ℓ) * multiplier D ≤ C

theorem exists_bound (D ℓ : ℝ) : ∃ C, Bound D ℓ C := by
  refine ⟨max 1 (max (ceiling D ^ 2) (max ((D^2/2)^ℓ)
    (max (2 * ((D^2/2)^(ℓ-1) * (lip D + ceiling D ^ 2 * multiplier D)))
      (2 * ceiling D / (2-ℓ) * multiplier D)))), ?_⟩
  constructor <;> simp [le_max_iff]

namespace Bound

variable {D ℓ C : ℝ}

theorem pos (h : Bound D ℓ C) : 0 < C := one_pos.trans_le h.ge

theorem total (h : Bound D ℓ C) (K : ℕ) : 1 ≤ C * poly K :=
  one_le_mul_of_one_le_of_one_le h.ge (poly_ge _)

theorem total_pos (h : Bound D ℓ C) (K : ℕ) : 0 < C * poly K :=
  one_pos.trans_le (h.total K)

theorem tail_le (h : Bound D ℓ C) (K : ℕ) : ceiling D ^ 2 ≤ C * poly K :=
  h.tail.trans (le_mul_of_one_le_right h.pos.le (poly_ge _))

theorem ordinary_le (h : Bound D ℓ C) (hl : 1 < ℓ) {a δ d m : ℝ} (K : ℕ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 0 ≤ m) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hu : a ≤ D ^ 2 / 2)
    (he : a ≤ lip D * δ + ceiling D ^ 2 * (multiplier D * poly K * (m + exp (-K))) / d) :
    a ^ ℓ ≤ C / 2 * poly K * d ^ (-ℓ) * (δ / d + m + exp (-K)) := by
  let L := δ / d + m + exp (-K)
  have hp := poly_pos K
  have h0 : 0 ≤ L := by unfold L; positivity
  have h1 : δ ≤ L := by
    unfold L
    linarith only [le_div_self hδ hd hd', hm, exp_pos (-(K:ℝ))]
  have h2 : m + exp (-K) ≤ L := by unfold L; linarith only [div_nonneg hδ hd.le]
  have hi := inverse_bound hl hd hd'
  have hi' : 1 ≤ d ^ (-ℓ) := ((one_le_inv₀ hd).mpr hd').trans hi
  have h3 : δ ≤ poly K * d ^ (-ℓ) * L :=
    h1.trans (le_mul_of_one_le_left h0 (one_le_mul_of_one_le_of_one_le (poly_ge K) hi'))
  have h4 : poly K * (m + exp (-K)) / d ≤ poly K * d ^ (-ℓ) * L := by
    rw [div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi hp.le) h2 (by positivity) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (lip_pos D).le
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg (ceiling D)) (multiplier_pos D).le)
  have h7 : a ≤ (lip D + ceiling D ^ 2 * multiplier D) * (poly K * d ^ (-ℓ) * L) := by
    rw [div_eq_mul_inv] at he h6
    linarith only [he,h5,h6]
  have h8 : 0 ≤ (D^2 / 2) ^ (ℓ-1) := by positivity
  refine (linearize hl ha hu).trans ((mul_le_mul_of_nonneg_left h7 h8).trans ?_)
  change _ ≤ _ * L
  linarith only [mul_le_mul_of_nonneg_right h.linear
    (show 0 ≤ poly K * d ^ (-ℓ) * L by positivity)]

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
