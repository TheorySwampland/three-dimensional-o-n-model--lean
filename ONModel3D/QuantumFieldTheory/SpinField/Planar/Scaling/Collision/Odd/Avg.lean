module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! Complementing the copy assignment is a permutation of the
averaging set. Exchange of the two copies may therefore be applied
only to the fixed inner legs of a folded reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica.Free (Legs swap)
open Replica.Probe (assign)
open Collision.Ring (Stack scaled_swap scaled_perm)

theorem swap_assign (P : List Site) (σ : Fin P.length → Bool) :
    swap (assign P σ) = assign P (fun i => !(σ i)) := by
  rw [swap, assign, List.map_ofFn]
  rfl

private theorem sum_swap (P : List Site) (F : Legs → ℝ) :
    (∑ σ, F (swap (assign P σ))) = ∑ σ, F (assign P σ) := by
  have hs : Function.Involutive (fun σ : Fin P.length → Bool => fun i => !(σ i)) := by
    intro σ
    funext i
    simp
  simp only [swap_assign]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ hs) (fun σ => F (assign P σ))

theorem avg_swap (P N : List Site) (F : Legs → Legs → ℝ) :
    avg P N (fun U V => F (swap U) (swap V)) = avg P N F := by
  simp only [avg, sum_swap N]
  rw [sum_swap P (fun U => ∑ τ, F U (assign N τ))]

variable (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (Δ B : ℝ) (P N : List Site)

theorem folded_swap_at (X Y : Legs) :
    foldedAt S ν z n Γ B P N (swap X) (swap Y) = foldedAt S ν z n Γ B P N X Y := by
  have he (U V : Legs) : swap (U ++ V) = swap U ++ swap V := List.map_append
  rw [foldedAt, ← avg_swap]
  simp only [foldedAt, Stack.read, ← he, scaled_swap]

theorem folded_perm_at {X X' Y Y' : Legs} (hx : X.Perm X') (hy : Y.Perm Y') :
    foldedAt S ν z n Γ B P N X Y = foldedAt S ν z n Γ B P N X' Y' := by
  unfold foldedAt
  apply congrArg (· / normalAt Γ B N.length)
  apply avg_congr
  intro σ τ
  exact scaled_perm ν z n _ _ (hx.append_right _) (hy.append_right _)

theorem folded_swap (X Y : Legs) :
    folded S ν z n Δ B P N (swap X) (swap Y) = folded S ν z n Δ B P N X Y :=
  folded_swap_at S ν z n (Ring.homogeneous Δ) B P N X Y

theorem folded_perm {X X' Y Y' : Legs} (hx : X.Perm X') (hy : Y.Perm Y') :
    folded S ν z n Δ B P N X Y = folded S ν z n Δ B P N X' Y' :=
  folded_perm_at S ν z n (Ring.homogeneous Δ) B P N hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
