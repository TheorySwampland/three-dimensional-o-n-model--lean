module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica
import Mathlib.Algebra.BigOperators.Fin

/-! Resolve the finite recursion into ordered paths. Every ordinary
arrow is marked by one of the two layer choices. The final visit at
the root is present even in the empty path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica

open Filter StatisticalMechanics Susceptibility.Average
open Current.Field.Trail (Weight Radius Column hold hold_mono hold_nonneg step step_apply step_sum full)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

open PhaseDiagram.XY.Current (Arrow)
open Finset
open scoped Classical

abbrev Step (E : Type) := Arrow E × Bool
abbrev Word (E : Type) := List (Step E)

/-- The head of each edge is the tail of the next, ending at `i`. -/
def Ends (i : V) : Word E → V → Prop
  | [], x => x = i
  | a :: p, x => R.base.tail a.1 = x ∧ Ends i p (R.base.head a.1)

/-- Charge added to both residual insertions. -/
def offset : Word E → V → ℤ
  | [] => 0
  | a :: p => transfer R a.1 a.2 0 + offset p

def stops (i : V) : Word E → V → ℕ
  | [] => tag i
  | a :: p => tag (R.base.tail a.1) + stops i p

def rates : Word E → ℝ
  | [] => 1
  | a :: p => R.J a.1.1 / 2 * rates p

def factor (d r : V → ℕ) : ℝ :=
  ∏ x, ((d x).factorial : ℝ) / ((d x + r x).factorial : ℝ)

omit [DecidableEq V] in
theorem factor_zero (d : V → ℕ) : factor d 0 = 1 := by
  simp only [factor,Pi.zero_apply,add_zero]
  exact Finset.prod_eq_one fun x _ => div_self (by positivity)

theorem factor_step (d r : V → ℕ) (x : V) :
    factor d (tag x + r) = (d x + 1 : ℝ)⁻¹ * factor (d + tag x) r := by
  rw [factor,factor,← Finset.mul_prod_erase _ _ (mem_univ x),
    ← Finset.mul_prod_erase _ (fun y => (((d + tag x) y).factorial : ℝ) /
      ((d + tag x) y + r y).factorial) (mem_univ x),← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun y hy => ?_)
  · simp only [Pi.add_apply,tag,Pi.single_eq_same,← Nat.add_assoc,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  · simp [tag,(mem_erase.mp hy).1]

def ticket (i : V) (c : (V → ℤ) → ℝ) (p : Word E) (x : V) (Q : V → ℤ) (d : V → ℕ) : ℝ :=
  if Ends R i p x then rates R p * factor d (stops R i p) * c (Q + offset R p) else 0

omit [Fintype E] in
theorem ticket_nil (i : V) (c : (V → ℤ) → ℝ) (x : V) (Q : V → ℤ) (d : V → ℕ) :
    ticket R i c [] x Q d = if x = i then (d x + 1 : ℝ)⁻¹ * c Q else 0 := by
  have he : factor d (tag i) = (d i + 1 : ℝ)⁻¹ := by
    simpa only [factor_zero,add_zero,mul_one] using factor_step d 0 i
  by_cases hx : x = i <;> simp [ticket,Ends,rates,offset,stops,he,hx]

omit [Fintype E] in
theorem ticket_cons (i : V) (c : (V → ℤ) → ℝ) (a : Step E) (p : Word E)
    (x : V) (Q : V → ℤ) (d : V → ℕ) :
    ticket R i c (a :: p) x Q d =
      if R.base.tail a.1 = x then
        (d x + 1 : ℝ)⁻¹ * (R.J a.1.1 / 2 *
          ticket R i c p (R.base.head a.1) (transfer R a.1 a.2 Q) (d + tag x))
      else 0 := by
  have he : Q + transfer R a.1 a.2 0 = transfer R a.1 a.2 Q := by
    unfold transfer
    split <;> abel
  rw [ticket,Ends,ticket,rates,stops,offset,← add_assoc Q,he]
  by_cases h : R.base.tail a.1 = x
  · simp only [h,true_and,ite_true,factor_step]
    split <;> ring
  · simp [h]

theorem walk_eq (i : V) (c : (V → ℤ) → ℝ) (k : ℕ) (x : V)
    (Q : V → ℤ) (d : V → ℕ) :
    walk R i c k x Q d =
      ∑ p : Fin k → Step E, ticket R i c (List.ofFn p) x Q d := by
  induction k generalizing x Q d with
  | zero => simp [walk,ticket_nil]
  | succ k ih =>
    rw [walk_succ,← (Fin.consEquiv (fun _ : Fin (k+1) => Step E)).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_filter,Finset.mul_sum]
    simp only [List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,ticket_cons]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : R.base.tail a = x
    · simp only [ha,ite_true,ih,Finset.mul_sum]
    · simp [ha]

omit [Fintype E] in
theorem ticket_nonneg (i : V) {c : (V → ℤ) → ℝ} (hc : ∀ Q, 0 ≤ c Q)
    (p : Word E) (x : V) (Q : V → ℤ) (d : V → ℕ) :
    0 ≤ ticket R i c p x Q d := by
  have hr (p : Word E) : 0 ≤ rates R p := by
    induction p with
    | nil => exact zero_le_one
    | cons a p ih => exact mul_nonneg (div_nonneg (R.ferro _) zero_le_two) ih
  have hf : 0 ≤ factor d (stops R i p) := Finset.prod_nonneg fun _ _ => by positivity
  exact ite_nonneg (mul_nonneg (mul_nonneg (hr _) hf) (hc _)) le_rfl

/-- The list of removed arrows can be summed before the remaining counts. -/
theorem contribution_list (i : V) (A B : V → ℤ) (k : ℕ) (n : E ⊕ V → ℕ) :
    contribution R i A B k n =
      ∑ p : Fin k → Step E,
        ticket R i (amount R n A B) (List.ofFn p) i 0 (visits R n (A-B)) :=
  walk_eq _ _ _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica
end
