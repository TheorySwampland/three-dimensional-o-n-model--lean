module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Selection

/-! Normalize the fourth-power taper by its maximum times the
number of sites in one sampling window. The normalization is used
only in the overlap estimate and is restored in the total charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Scaling.Thermal.Length.Weak.Choose
open Scaling.Thermal.Length.Weak (level)
open NonGaussian (betaChi)
open NonGaussian.Bridge (response)

variable {s t n L : ℕ}

def normal (s t : ℕ) := (2*(s:ℝ))^4 * ((box (3*t)).card:ℝ)

theorem normal_pos (hs : 1 ≤ s) (t : ℕ) : 0 < normal s t := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [normal,box_card]
  positivity

theorem charge_unit (hs : 1 ≤ s) (t : ℕ) (z : Site) :
    Weak.Choose.weight s z / normal s t ≤ ((box (3*t)).card:ℝ)⁻¹ := by
  have hc : 0 < ((box (3*t)).card:ℝ) := by rw [box_card]; positivity
  rw [div_le_iff₀ (normal_pos hs _),normal,← mul_assoc,mul_right_comm,
    inv_mul_cancel₀ hc.ne',one_mul]
  exact weight_le _ _

def factor (L : ℕ) := 1 + (L:ℝ)^3

theorem factor_ge (L : ℕ) : 1 ≤ factor L := le_add_of_nonneg_right (by positivity)

theorem overhead_le (L : ℕ) (ht : 1 ≤ t) (hi : t ≤ s) (hn : n*(8*t) ≤ s) :
    overhead s t n L ≤ factor L * ((s:ℝ)/t) * normal s t := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hK : 1 ≤ (s:ℝ)/t := (one_le_div hp).mpr (Nat.cast_le.mpr hi)
  have hb : (n:ℝ) ≤ (s:ℝ)/t :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast
      (Nat.mul_le_mul_left n (by omega : t ≤ 8*t)).trans hn)
  have hc : ((box t).card:ℝ) ≤ (box (3*t)).card :=
    Nat.cast_le.mpr (Finset.card_le_card (Cut.box_subset (by omega)))
  rw [overhead,limit,factor,normal,add_mul,add_mul,one_mul]
  refine add_le_add (mul_le_mul hb ?_ (by positivity) (by positivity)) ?_
  · rw [mul_comm ((2*(s:ℝ))^4)]
    exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) s]) _)
      (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (L:ℝ)^3 by positivity)) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hK) (by positivity))

def toll (β c : ℝ) (L s t : ℕ) :=
  normal s t * (price c (factor L) * ((s:ℝ)/t)^(2/3:ℝ) *
    ((box (3*t)).card:ℝ)^2 * level β t^2)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {β c : ℝ}
    (G : NonGaussian.Bridge.Graph (Option I) E) (q : Option I → ℝ)
    (P : Site → Option I) (p : I → Site) (w : List (Option I))

theorem stop_weight (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hu : n*(8*t) ≤ s)
    (hc : 0 < c) (hq : 0 ≤ q) (hr : full G q P β s)
    {r : Option I → ℝ}
    (hp : Clock G q P (fun _ => r) (admitted p s t n L w) β c s t) (y : Option I) :
    charge (admitted p s t n L w) (Weak.Choose.weight s) G P (box (3*s)) P (tile t) (fun _ => r) q y ≤
      toll β c L s t * ∑ v ∈ box (3*s), response G q y (P v) := by
  classical
  let Z := admitted p s t n L w
  let a (z : Site) := Weak.Choose.weight s z / normal s t
  have hi : 1 ≤ s := by omega
  have h₀ : Z ⊆ box (2*s) := Finset.filter_subset _ _
  have hu' := normal_pos hi t
  have h₁ : ∀ z ∈ Z, 0 ≤ a z := fun z _ => div_nonneg (weight_nonneg _ _) hu'.le
  have h₂ : ∀ z ∈ Z, a z ≤ ((box (3*t)).card:ℝ)⁻¹ := fun z _ => charge_unit hi t z
  have h₃ : (∑ z ∈ Z, a z) ≤ factor L*((s:ℝ)/t) := by
    unfold a
    rw [← Finset.sum_div,div_le_iff₀ hu']
    exact (admitted_le p hi hn hL t w).trans (overhead_le L ht (by omega) hu)
  have h₄ := stop G q P hβ ht hs hc (factor_ge L) hq hr h₀ h₁ h₂ h₃ hp y
  rw [toll,mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄ hu'.le)
  rw [charge,charge,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by
    rw [← mul_assoc,show normal s t * a z = Weak.Choose.weight s z by unfold a; field_simp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
