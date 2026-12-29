module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Rate.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square kernel has a uniform row sum over microcells, including
different stop labels at the same position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset StatisticalMechanics PhaseDiagram.Decay.Radial
open scoped BigOperators

theorem kernel_square_sum (S : Finset Site) (q : Site) {X c ρ : ℝ}
    (hX : 1 ≤ X) (hc : 1 ≤ c) (hρ : 0 ≤ ρ) (hρ' : 2*ρ < 3)
    (hS : ∀ p ∈ S, (rad (q-p) : ℝ) ≤ c*X) :
    (∑ p ∈ S, kernel X ρ p q ^ 2) ≤ shellConstant (2*ρ) * c^(3-2*ρ) * X^3 := by
  let H := ⌊c*X⌋₊
  have hcX : 1 ≤ c*X := one_le_mul_of_one_le_of_one_le hc hX
  have hH : 1 ≤ H := Nat.le_floor (by simpa using hcX)
  have hHX : (H : ℝ) ≤ c*X := Nat.floor_le (zero_le_one.trans hcX)
  let T := S.image fun p => q - p
  have hT (p : Site) (hp : p ∈ T) : rad p ≤ H := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact Nat.le_floor (hS v hv)
  have hschell := shellConstant_one hρ'
  calc
    _ = X^(2*ρ) * ∑ p ∈ T, (1 + (rad p : ℝ)) ^ (-(2*ρ)) := by
      rw [show T = S.image (fun p => q-p) from rfl, sum_image (fun _ _ _ _ e => sub_right_inj.mp e),
        mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have hb : 0 ≤ X / (1 + (rad (q-p) : ℝ)) := by positivity
      rw [kernel, ← Real.rpow_mul_natCast hb]
      push_cast
      rw [mul_comm ρ 2, Real.div_rpow (zero_le_one.trans hX) (by positivity),
        Real.rpow_neg (by positivity), div_eq_mul_inv]
    _ ≤ X^(2*ρ) * (shellConstant (2*ρ) * (H : ℝ)^(3-2*ρ)) :=
      mul_le_mul_of_nonneg_left (finite_radial_sum T hH hT (by positivity) hρ') (by positivity)
    _ ≤ X^(2*ρ) * (shellConstant (2*ρ) * (c*X)^(3-2*ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hHX (sub_nonneg.mpr hρ'.le))
        (zero_le_one.trans hschell)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (zero_le_one.trans hc) (zero_le_one.trans hX),
        show X^(2*ρ) * (shellConstant (2*ρ) * (c^(3-2*ρ) * X^(3-2*ρ))) =
          shellConstant (2*ρ) * c^(3-2*ρ) * (X^(2*ρ)*X^(3-2*ρ)) by ring,
        ← Real.rpow_add (zero_lt_one.trans_le hX), show 2*ρ + (3-2*ρ) = 3 by ring,
        Real.rpow_ofNat]

theorem position_card (S : Finset Site) (q : Site) {X c : ℝ}
    (hX : 1 ≤ X) (hc : 1 ≤ c) (hS : ∀ p ∈ S, (rad (q-p) : ℝ) ≤ c*X) :
    (S.card : ℝ) ≤ 27*c^3*X^3 := by
  let H := ⌊c*X⌋₊
  have hcX : 1 ≤ c*X := one_le_mul_of_one_le_of_one_le hc hX
  have hHX : (H : ℝ) ≤ c*X := Nat.floor_le (zero_le_one.trans hcX)
  have hs : S ⊆ move q (box H) := by
    intro p hp
    have ht : rad (q-p) ≤ H := Nat.le_floor (hS p hp)
    have he : p-q ∈ box H := by
      rw [mem_box_iff, show p-q = -(q-p) by abel, rad_neg]
      exact ht
    simpa only [show q + (p-q) = p by abel] using (mem_move q (p-q)).mpr he
  calc
    _ ≤ ((move q (box H)).card : ℝ) := by exact_mod_cast card_le_card hs
    _ = (2*(H:ℝ)+1)^3 := by simp [move, card_box]
    _ ≤ (3*(c*X))^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hHX, hcX]) _
    _ = _ := by ring

def rowConstant (c ρ : ℝ) : ℝ := 27*c^3 + shellConstant (2*ρ)*c^(3-2*ρ)

/-- Retaining every allowed stop label costs its cardinality. -/
theorem weighted_rows {J : Type} (S : Finset Site) (U : Finset J) (q : Site) {X c ρ b : ℝ}
    (hX : 1 ≤ X) (hc : 1 ≤ c) (hρ : 0 ≤ ρ) (hρ' : 2*ρ < 3) (hb : 0 ≤ b)
    (hS : ∀ p ∈ S, (rad (q-p) : ℝ) ≤ c*X) (B : Site × J → ℝ)
    (hB : ∀ i ∈ S ×ˢ U, B i ≤ b) :
    (∑ i ∈ S ×ˢ U, B i) ≤ rowConstant c ρ * U.card * X^3 * b ∧
    (∑ i ∈ S ×ˢ U, B i * kernel X ρ i.1 q ^ 2) ≤ rowConstant c ρ * U.card * X^3 * b := by
  have hc0 := zero_le_one.trans hc
  have hsc := zero_le_one.trans (shellConstant_one hρ')
  have hc₁ : 27*c^3 ≤ rowConstant c ρ := le_add_of_nonneg_right
    (mul_nonneg hsc (Real.rpow_nonneg hc0 _))
  have hc₂ : shellConstant (2*ρ) * c^(3-2*ρ) ≤ rowConstant c ρ :=
    le_add_of_nonneg_left (by positivity)
  constructor
  · refine (sum_le_sum hB).trans ?_
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    have h := (position_card S q hX hc hS).trans
      (mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ X^3))
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg U.card)) hb
    convert h' using 1
    ring
  · refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hB i hi) (sq_nonneg _))).trans ?_
    rw [sum_product]
    simp only [sum_const, nsmul_eq_mul]
    simp_rw [mul_assoc, ← mul_sum]
    have h := (kernel_square_sum S q hX hc hρ hρ' hS).trans
      (mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ X^3))
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg U.card) hb)
    convert h' using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
