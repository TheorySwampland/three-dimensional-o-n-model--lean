module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread.Mask.Definition

/-! Projection to a physical column commutes with inserting and reversing the four masks. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread

open Light.Slab
open Recovery.Plane
open Balance.Heat.Board.Pillow (Active)
open Defect.Cell (board faces ports)

private theorem map_append {A B : Type} {m n : ℕ} (f : A → B)
    (x : Fin m → A) (y : Fin n → A) :
    f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := by
  funext t
  induction t using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem map_cons {A B : Type} {n : ℕ} (f : A → B) (a : A) (u : Fin n → A) :
    f ∘ Fin.cons (α := fun _ => A) a u = Fin.cons (α := fun _ => B) (f a) (f ∘ u) := by
  funext t
  induction t using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]

private theorem map_masks {A B : Type} {m n : ℕ}
    (h : m = (n+1)+(n+1)+((n+1)+(n+1))) (f : A → B) (a : A)
    (u v w z : Fin n → A) :
    (fun t => f (Quarter.masks h a u v w z t)) =
      Quarter.masks h (f a) (f ∘ u) (f ∘ v) (f ∘ w) (f ∘ z) := by
  simp only [Quarter.masks, Quarter.apply_chain, map_cons]
  rfl

theorem marks (d a u c : ℕ+) (b k n : ℕ) {l : ℕ}
    (h : l = (k+b+k+1)+(k+b+k+1)+((k+b+k+1)+(k+b+k+1)))
    (x y : Four (Active d b n × Active d b n)) (s : Bool) :
    Column.marks d a u c n (pattern k (faces d a u c false b n) h x y) s =
      label d b k n h (if s then y else x) := by
  funext i
  let read (q : (board d a u c false).Ports n 1 × (board d a u c false).Ports n 1) :
      Angular.Bits n × Angular.Bits n :=
    (q.1 (ports d a u c false (s,i)), q.2 (ports d a u c false (s,i)))
  let pick (z : Active d b n × Active d b n) := if s then z.2 else z.1
  have hstamp (v w : Active d b n × Active d b n) :
      Option.map read ∘ stamps k (faces d a u c false b n (v.1,w.1))
        (faces d a u c false b n (v.2,w.2)) =
      stamps k (fun t => pick (v.1,w.1) t i) (fun t => pick (v.2,w.2) t i) := by
    simp only [stamps, map_append]
    simp only [Function.comp_def, Option.map_none, Option.map_some, read, pick, Defect.Cell.faces_apply]
  change (fun t => Option.map read (pattern k (faces d a u c false b n) h x y t)) = _
  rw [pattern, map_masks]
  simp only [hstamp, Option.map_none]
  cases s <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread
end
