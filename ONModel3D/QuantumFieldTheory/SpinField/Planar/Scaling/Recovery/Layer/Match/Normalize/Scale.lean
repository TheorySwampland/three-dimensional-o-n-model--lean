module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The main and auxiliary features have different weights. A
single small regularization is used for the constant term and the
main quadratic form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

abbrev Slot (I J : Type) := I ⊕ (J × Fin 2)

variable {I J : Type} {t : ℝ}

def main (x : Slot I J → ℝ) : I → ℝ := fun i => x (.inl i)

def power [Fintype I] (x : Slot I J → ℝ) := ∑ i, main x i ^ 2

def energy [Fintype J] (x : Slot I J → ℝ) :=
  (∑ i, ∑ j, x (.inr (i,j)) ^ 2)/(2*(Fintype.card J:ℝ))

def weight (I J : Type) [Fintype J] (t : ℝ) : Slot I J → ℝ :=
  Sum.elim (fun _ => t^2) (fun _ => (2*(Fintype.card J:ℝ))⁻¹)

theorem power_nonneg [Fintype I] (x : Slot I J → ℝ) : 0 ≤ power x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg [Fintype J] (x : Slot I J → ℝ) : 0 ≤ energy x := by
  unfold energy
  positivity

theorem weight_nonneg (I J : Type) [Fintype J] (t : ℝ) : ∀ i, 0 ≤ weight I J t i := by
  rintro (i | p)
  · exact sq_nonneg _
  · change 0 ≤ (2*(Fintype.card J:ℝ))⁻¹
    positivity

theorem weight_le (I J : Type) [Fintype J] (ht : 0 < t) (hb : t ≤ 1) :
    ∀ i, weight I J t i ≤ 1 := by
  rintro (i | p)
  · exact (pow_le_pow_left₀ ht.le hb 2).trans_eq (one_pow _)
  · change (2*(Fintype.card J:ℝ))⁻¹ ≤ 1
    by_cases hc : Fintype.card J = 0
    · simp [hc]
    apply inv_le_one_of_one_le₀
    have hn : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    linarith

variable [Fintype I] [Fintype J]

def scale (t : ℝ) (x : Slot I J → ℝ) := size (weight I J t) t x

def read (t : ℝ) (x : Slot I J → ℝ) : I → ℝ := fun i => main x i / scale t x

theorem le_scale (t : ℝ) (x : Slot I J → ℝ) : t ≤ scale t x :=
  le_size (weight_nonneg I J t) t x

theorem main_le (ht : 0 < t) (x : Slot I J → ℝ) (i : I) :
    t * |main x i| ≤ scale t x := by
  have h := coordinate (weight_nonneg I J t) t x (.inl i) (v := t) le_rfl
  rwa [abs_of_pos ht] at h

theorem scale_sq (t c : ℝ) (x : Slot I J → ℝ) :
    scale t (c • x) ^ 2 = t^2 + c^2 * (t^2 * power x + energy x) := by
  rw [scale,size_sq (weight_nonneg I J t),Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,mul_pow,
    power,main,energy,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  rw [mul_add]
  simp only [Finset.mul_sum]
  congr 2
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
end
