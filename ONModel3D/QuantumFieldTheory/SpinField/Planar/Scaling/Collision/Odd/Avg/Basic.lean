module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Definition

/-! Exterior labels retain their positions and counts under every
assignment of copies. Averaging these assignments preserves constants
and order, including for empty words and repeated labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica.Free (Legs)
open Replica.Probe (assign assign_length mem_assign)

theorem Target.outer {n d : ℕ} {H B : ℝ} {P N : List Site} (ht : Target n H B d P N)
    (σ : Fin P.length → Bool) (τ : Fin N.length → Bool) :
    Outer n H B d (assign P σ) (assign N τ) where
  pos := ht.pos
  large := ht.large
  lengthP := by rw [assign_length]; exact ht.lengthP
  lengthN := by rw [assign_length]; exact ht.lengthN
  left _ hi := ht.left _ (mem_assign hi)
  right _ hi := ht.right _ (mem_assign hi)
  plain _ hi _ hj := ht.plain _ (mem_assign hi) _ (mem_assign hj)

variable (P N : List Site)

theorem avg_add (F G : Legs → Legs → ℝ) :
    avg P N (fun U V => F U V + G U V) = avg P N F + avg P N G := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (F G : Legs → Legs → ℝ) :
    avg P N (fun U V => F U V - G U V) = avg P N F - avg P N G := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (F : Legs → Legs → ℝ) (c : ℝ) :
    avg P N (fun U V => F U V * c) = avg P N F * c := by
  simp only [avg, ← Finset.sum_mul, mul_div_right_comm]

theorem avg_const_mul (c : ℝ) (F : Legs → Legs → ℝ) :
    avg P N (fun U V => c * F U V) = c * avg P N F := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_div (F : Legs → Legs → ℝ) (c : ℝ) :
    avg P N (fun U V => F U V / c) = avg P N F / c := by
  simp only [div_eq_mul_inv, avg_mul]

theorem avg_const (c : ℝ) : avg P N (fun _ _ => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← pow_add, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem avg_sum {I : Type} (s : Finset I) (F : I → Legs → Legs → ℝ) :
    avg P N (fun U V => ∑ i ∈ s, F i U V) = ∑ i ∈ s, avg P N (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, avg_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, avg_add, ih]

theorem abs_avg_le (F : Legs → Legs → ℝ) : |avg P N F| ≤ avg P N (fun U V => |F U V|) := by
  rw [avg, abs_div, abs_of_pos (show 0 < (2 : ℝ)^(P.length + N.length) by positivity)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)

variable {P N} {F G : Legs → Legs → ℝ} {c : ℝ}

theorem avg_congr (h : ∀ σ τ, F (assign P σ) (assign N τ) = G (assign P σ) (assign N τ)) :
    avg P N F = avg P N G := by
  simp only [avg, h]

theorem avg_mono (h : ∀ σ τ, F (assign P σ) (assign N τ) ≤ G (assign P σ) (assign N τ)) :
    avg P N F ≤ avg P N G :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => h σ τ) (by positivity)

theorem avg_nonneg (h : ∀ σ τ, 0 ≤ F (assign P σ) (assign N τ)) : 0 ≤ avg P N F :=
  div_nonneg (Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => h σ τ) (by positivity)

theorem avg_le_of_forall (h : ∀ σ τ, F (assign P σ) (assign N τ) ≤ c) : avg P N F ≤ c :=
  (avg_mono (G := fun _ _ => c) h).trans_eq (avg_const P N c)

theorem abs_avg_le_of_forall (h : ∀ σ τ, |F (assign P σ) (assign N τ)| ≤ c) :
    |avg P N F| ≤ c :=
  (abs_avg_le P N F).trans (avg_le_of_forall h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
