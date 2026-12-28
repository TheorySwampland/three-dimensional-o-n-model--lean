module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Sparse

/-! The cost of all later losses at the common stopping table.
The bound is uniform in the present vertex, including a vertex
where the total remaining ordinary mass vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak.Loss (damage)

variable {α β ζ : Type} [DecidableEq α] {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (Z : Finset ζ) (U : ζ → Finset α) (w : ζ → ℝ)
    (G : NonGaussian.Bridge.Graph I E) (P : α → I) (F : Finset β) (Q : β → I)
    (T : ζ → Finset α) (p : ζ → I → ℝ) (q : I → ℝ) (y : I)
    {A : Finset α} {L m M N C B : ℝ}

theorem stopped_charge (hq : 0 ≤ q) (hm : 0 < m) (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hw : ∀ z ∈ Z, 0 ≤ w z) (hu : ∀ z ∈ Z, U z ⊆ A)
    (ht : ∀ z ∈ Z, U z ⊆ T z) (hn : ∀ z ∈ Z, ((U z).card:ℝ) ≤ N)
    (hh : ∀ z ∈ Z, ∀ i ∈ T z, ∑ j ∈ T z, response G q (P i) (P j) ≤ C)
    (hl : ∀ i ∈ A, m ≤ ∑ v ∈ F, response G q (P i) (Q v))
    (hr : ∀ i ∈ A, ∑ v ∈ F, response G q (P i) (Q v) ≤ M)
    (hs : ∀ i ∈ A, ∑ j ∈ A, load Z U w j * response G q (P i) (P j) ≤ B)
    (hp : ∀ z ∈ Z, damage G (p z) (T z) P q + 2 * ((T z \ U z).card:ℝ) * C ≤ L) :
    charge Z w G P F Q T p q y ≤
      ((∑ z ∈ Z, w z) * L + 2 * N * (M/m)^2 * B) * ∑ v ∈ F, response G q y (Q v) := by
  have hd := line G q A P (load Z U w) y F Q
    (fun i _ => load_nonneg Z U w hw i) hm.le hM hB hl hr hs
  refine (charge_le Z U w G P F Q T p q y hq hM hw hu ht hn hh hr hp).trans ?_
  rw [add_mul, mul_right_comm (∑ _z ∈ Z, w _z), mul_assoc (∑ _z ∈ Z, w _z)]
  refine add_le_add le_rfl ?_
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hd (mul_nonneg hN hM)).trans_eq ?_)
  · ring
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
