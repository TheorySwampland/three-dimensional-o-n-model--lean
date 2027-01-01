module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Extend


/-! A change in a single head slot is exact for normal inputs
when its tested form agrees on atoms of every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


open Flow.Slot (point)
open Initial (Tested Separate product_tested)
open Placement (stack place)
open Function (update update_self update_of_ne)

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    {P Q : Layout F q u (k+1)}

theorem reset {X : Type} (x : Fin (k+1) → X) (z : X) :
    Function.update x 0 z = Fin.cons z (fun i => x i.succ) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [update_self]; rfl
  | succ i => rw [update_of_ne i.succ_ne_zero]; rfl

theorem unary (R : Layout F q q 1) (t : Table.Map (Flow.Slot.Local F q)) :
    Tested (fun x => N.eval _ (R.product η hA hq (fun _ => x)) t) := by
  have he (x : Mass F q) : Function.update (fun _ : Fin 1 => (0 : Mass F q)) 0 x =
      (fun _ => x) := by
    funext i
    rw [Subsingleton.elim i 0,update_self]
  have ht := product_tested R η hA hq (fun _ => 0) 0 t
  simpa only [he] using ht

theorem transform (f : Mass F q → Mass F q)
    (ht : ∀ t, Tested (fun x => N.eval _ (f x) t))
    (g : Flow.Slot.Local F q → Flow.Slot.Local F q)
    (hf : ∀ w, f (point η w) = point η (g w))
    (he : ∀ w, P.assemble (Function.update w 0 (g (w 0))) = Q.assemble w)
    (x : Fin (k+1) → Mass F q) :
    P.product η hA hq (Function.update x 0 (f (x 0))) = Q.product η hA hq x := by
  refine N.ext fun t => ?_
  let read := fun (L : Layout F q u (k+1)) y => N.eval _ (L.product η hA hq y) t
  have hr (L : Layout F q u (k+1)) : Separate (read L) :=
    fun y i => product_tested L η hA hq y i t
  let b := fun M => read P (Function.update x 0 (f M))
  have hb : Tested b := by
    obtain ⟨U,hU⟩ := hr P x 0
    obtain ⟨V,hV⟩ := ht U
    exact ⟨V,fun M => (hU _).trans (hV M)⟩
  have hx (w : Flow.Slot.Local F q) :
      b (point η w) = read Q (Function.update x 0 (point η w)) := by
    unfold b
    rw [hf]
    refine Initial.Place.mixed η 0 _ _ (hr P) (hr Q) (fun y => ?_) x
    let z := Function.update y 0 w
    have hu (r : Flow.Slot.Local F q) :
        Function.update (fun j => point η (y j)) 0 (point η r) =
          (fun j => point η (Function.update y 0 r j)) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    have hv := he z
    dsimp only [z] at hv
    rw [update_self,
      Function.update_idem] at hv
    rw [hu,hu]
    unfold read
    rw [P.product_point,Q.product_point,hv]
  have hh := congrFun (hb.ext_point η (hr Q x 0) hx) (x 0)
  rw [Function.update_eq_self] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point
end
