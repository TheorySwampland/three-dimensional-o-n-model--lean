module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic

/-! Sum first over the exposed and residual lists independently. Every
shuffle preserves the order in each list. Its binomial multiplicity turns
the total factorial into the two separate factorials in the loop expansion
of `ising-i/trace.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open Finset

variable {I E : Type} [Fintype E] (g : Graph I E) (J : E → ℝ)

theorem layer_sum {α : Type*} (s : Finset α) (F : α → List (I × I) → ℝ)
    (n : ℕ) (l : List (I × I)) :
    layer g J (fun d => ∑ a ∈ s, F a d) n l = ∑ a ∈ s, layer g J (F a) n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [layer,ih,Finset.mul_sum]
    rw [Finset.sum_comm]

theorem layer_succ (F : List (I × I) → ℝ) (n : ℕ) (l : List (I × I)) :
    layer g J F (n+1) l =
      ∑ e, (2 * J e) * layer g J (fun w => F ((g.left e, g.right e) :: w)) n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [layer]
    conv_lhs => arg 2; ext e; rw [ih,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [layer,mul_sum]
    exact sum_congr rfl fun f _ => by rw [mul_left_comm]

/-- The two orders in the exponential expansion of the disclosed graph
and of the graph still available after disclosure. -/
def doubleLayer (F : List (I × I) → List (I × I) → ℝ) (k m : ℕ) : ℝ :=
  layer g J (fun d => layer g J (F d) m []) k []

private theorem doubleLayer_add (F G : List (I × I) → List (I × I) → ℝ) (k m : ℕ) :
    doubleLayer g J (fun d r => F d r + G d r) k m =
      doubleLayer g J F k m + doubleLayer g J G k m := by
  unfold doubleLayer
  simp only [layer_add]

private theorem doubleLayer_succ (F : List (I × I) → List (I × I) → ℝ) (k m : ℕ) :
    (∑ e, (2 * J e) * doubleLayer g J
      (fun d r => F ((g.left e,g.right e)::d) r + F d ((g.left e,g.right e)::r)) k m) =
    doubleLayer g J F (k+1) m + doubleLayer g J F k (m+1) := by
  simp only [doubleLayer_add,mul_add,sum_add_distrib]
  unfold doubleLayer
  simp only [layer_succ,layer_sum,layer_const_mul]

private theorem binomial_step (A : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n,
      (n.choose p.1 : ℝ) * (A (p.1+1) p.2 + A p.1 (p.2+1))) =
    ∑ p ∈ antidiagonal (n+1), ((n+1).choose p.1 : ℝ) * A p.1 p.2 := by
  have h := Finset.Nat.sum_antidiagonal_succ' (n := n)
    (f := fun p => (n.choose p.1 : ℝ) * A p.1 p.2)
  rw [Finset.Nat.sum_antidiagonal_succ] at h
  simp only [Nat.choose_zero_right,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_add] at h
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ,Nat.cast_add,
    mul_add,add_mul,sum_add_distrib]
  linarith only [h]

theorem layer_split (F : List (I × I) → List (I × I) → ℝ) (n : ℕ) :
    layer g J (fun l => Loop.split l F) n [] =
      ∑ p ∈ antidiagonal n, (n.choose p.1 : ℝ) * doubleLayer g J F p.1 p.2 := by
  induction n generalizing F with
  | zero => simp [doubleLayer,layer,Loop.split]
  | succ n ih =>
    rw [layer_succ,← binomial_step]
    simp only [Loop.split,ih,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← doubleLayer_succ,mul_sum]
    exact sum_congr rfl fun e _ => by rw [mul_left_comm]

theorem divided_layer_split (F : List (I × I) → List (I × I) → ℝ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * layer g J (fun l => Loop.split l F) n [] =
      ∑ p ∈ antidiagonal n, (p.1.factorial : ℝ)⁻¹ *
        ((p.2.factorial : ℝ)⁻¹ * doubleLayer g J F p.1 p.2) := by
  rw [layer_split,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨k,m⟩ := p
  rw [mem_antidiagonal] at hp
  change k + m = n at hp
  subst n
  have hc : (((k+m).choose k : ℕ) : ℝ) * k.factorial * m.factorial =
      ((k+m).factorial : ℝ) := by
    exact_mod_cast (show (k+m).choose k * k.factorial * m.factorial = (k+m).factorial by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m))
  dsimp only
  field_simp
  rw [← hc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
