module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Change


/-! Associativity of the head placement, before and after
integrating arbitrary normal masses in the other slots. -/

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

theorem stack_one (x : Fin 1 → Family) : stack x = x 0 := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  exact Fin.append_left (x 0).2 Placement.empty.2 i

theorem place_twice {a b c : Spacing} {x y z : Point 2}
    (hz : z = x + a.val • y) (hc : c.val = a.val*b.val) (w : Family) :
    place x a (place y b w) = place z c w := by
  have he (t : Item) :
      Placement.shift x ((Placement.shift y (t.scale b)).scale a) =
        Placement.shift z (t.scale c) := by
    cases t <;>
      simp only [Item.scale,Placement.shift,Sum.map_inl,Sum.map_inr,smul_add,smul_smul,
        hc,hz,mul_assoc,add_assoc,add_comm (a.val • y) x]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => he _))

variable (R : Layout F q q 1)
    (hx : Q.center 0 = P.center 0 + (P.scale 0).val • R.center 0)
    (hc : (Q.scale 0).val = (P.scale 0).val * (R.scale 0).val)
    (ht : ∀ i : Fin k, Q.center i.succ = P.center i.succ)
    (hs : ∀ i : Fin k, Q.scale i.succ = P.scale i.succ)
include hx hc ht hs

theorem compose_atom (w : Fin (k+1) → Flow.Slot.Local F q) :
    P.assemble (Function.update w 0 (R.assemble (fun _ => w 0))) = Q.assemble w := by
  apply Subtype.ext
  unfold Layout.assemble
  dsimp only
  refine congrArg stack (funext fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    rw [Layout.families,Layout.families,update_self]
    change place _ _ (stack (R.families _)) = _
    rw [stack_one]
    exact place_twice hx hc _
  | succ i =>
    rw [Layout.families,Layout.families,update_of_ne i.succ_ne_zero,ht,hs]

theorem compose_product (x : Fin (k+1) → Mass F q) :
    P.product η hA hq (Function.update x 0 (R.product η hA hq (fun _ => x 0))) =
      Q.product η hA hq x :=
  transform η hA hq _ (unary η hA hq R)
    (fun w => R.assemble (fun _ => w)) (fun w => R.product_point η hA hq (fun _ => w))
    (compose_atom R hx hc ht hs) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Point
end
