module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Turn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-! Local active marks in the ordered pillow face labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

namespace Time

private theorem map_append {I J : Type} (f : I → J) {m n : ℕ}
    (u : Fin m → I) (v : Fin n → I) (t : Fin (m+n)) :
    f (Fin.append u v t) = Fin.append (f ∘ u) (f ∘ v) t := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) t
  · rw [Fin.append_left, Fin.append_left]
    rfl
  · rw [Fin.append_right, Fin.append_right]
    rfl

theorem loop_map {I J : Type} (f : I → J) (L g : ℕ) (i j : Fin L → I)
    (t : Fin (2*L+2*g)) :
    Option.map f (loop L g i j t) = loop L g (f ∘ i) (f ∘ j) t := by
  unfold loop
  simp only [map_append (Option.map f), Function.comp_def, Option.map_some, Option.map_none]

end Time

namespace Pillow

/-- Select the within-row side, row, and column of a three-level active label. -/
def pick {I : Type} (u : Optimize.F I) (s r t : Bool) : I :=
  let row := if s then u.2 else u.1
  let columns := if r then row.2 else row.1
  if t then columns.2 else columns.1

theorem mark_apply {X : Type} (D : Double X) (d : ℕ+) (L g n : ℕ)
    (e : (Bool × Bool × Bool × Fin d.val) ≃ D.Cut 1)
    (u v x y : Optimize.F (Active d L n)) (s r t : Bool) (i : Fin d.val)
    (k : Fin (2*L+2*g)) :
    let E := labels D d L n e
    D.mark n 1 (Time.loop L g (fun a => (E u a,E x a)) (fun a => (E v a,E y a)) k)
        (e (s,r,t,i)) =
      Time.loop L g (fun a => (pick u s r t a i,pick x s r t a i))
        (fun a => (pick v s r t a i,pick y s r t a i)) k := by
  simp only [Double.mark, Time.loop_map, Function.comp_def, labels_apply, pick]

/-- Reading after a face permutation moves the selected depth to the front of the address. -/
theorem pick_face {I : Type} (u : Optimize.G I) (j : Fin 4) (τ s r t : Bool) :
    pick (if τ then (face I j u).2 else (face I j u).1) s r t =
      match j with
      | 0 => pick (if τ then u.2 else u.1) s r t
      | 1 => pick (if s then u.2 else u.1) τ r t
      | 2 => pick (if r then u.2 else u.1) τ s t
      | 3 => pick (if t then u.2 else u.1) τ s r := by
  fin_cases j <;> cases τ <;> cases s <;> cases r <;> cases t <;> rfl

end Pillow
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
