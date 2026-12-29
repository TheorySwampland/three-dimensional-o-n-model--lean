module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-! Successive time intervals use disjoint words of open side indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


open Heat.Board.Time (interval)

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {A : X → Matrix I I ℝ} {l m : ℕ} {P Q R : Matrix I I ℝ → Prop} {a b : ℝ}

theorem Separate.append (ha : Separate (interval A l) P a)
    (hb : Separate (interval A m) Q b)
    (hm : ∀ M N, P M → Q N → R (M*N)) :
    Separate (interval A (l+m)) R (a*b) := by
  have h := (ha.product hb hm).relabel (Fin.appendEquiv l m).symm
  have he : interval A (l+m) = fun w =>
      interval A l (((Fin.appendEquiv l m).symm w).1) *
      interval A m (((Fin.appendEquiv l m).symm w).2) := by
    funext w
    unfold interval
    rw [List.ofFn_add,List.prod_append]
    rfl
  rw [he]
  exact h

theorem Separate.singleton (ha : Separate A P a) :
    Separate (interval A 1) P a := by
  have he : interval A 1 = fun w => A (w 0) := by
    funext w
    simp [interval]
  rw [he]
  exact ha.relabel (Equiv.funUnique (Fin 1) X)

theorem prepend (q : ℕ) (ha : Separate (interval A l) square a)
    (hb : Separate (interval A m) square b) :
    Separate (interval A (q*l+m)) square (a^q*b) := by
  induction q with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,pow_zero,one_mul]
    exact hb
  | succ q ih =>
    rw [Nat.succ_mul,Nat.add_comm (q*l),Nat.add_assoc,pow_succ',mul_assoc]
    exact ha.append (ih.weaken (fun _ h => square_norm h) le_rfl) (fun _ _ => square_contract)

theorem separated_rank {r : ℝ} (q : ℕ)
    (ha : mass (panel (interval A l)) ≤ a) (hb : mass (panel (interval A m)) ≤ b)
    (hr : Separate A contract r) :
    Rank (interval A ((q+1)*l+m+1)) (a^(q+1)*b*r) := by
  have h₁ := separate_panel _ ha
  have h₂ := (separate_panel _ hb).append hr.singleton (R := square)
    (fun _ _ => square_contract)
  have h₃ := h₁.append (prepend q h₁ h₂) (R := traceUnit) (fun _ _ => square_mass)
  rw [Nat.succ_mul,Nat.add_comm (q*l),pow_succ']
  rw [Nat.add_assoc (l+q*l) m 1,Nat.add_assoc l (q*l) (m+1)]
  simp only [mul_assoc]
  exact h₃.rank

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
