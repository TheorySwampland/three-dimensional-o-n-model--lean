module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Mass


/-! Collapse a product of empty letters with one occupied slot. The equality holds on the actual local measure, before exterior testing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total

open Network Network.Flow Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass point)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout place stack)
open Report (vacuum)
open Initial.Place (blank)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v s : ℝ} {n k : ℕ}
    (L : Layout F q u k) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)

theorem vacant (c : Point 2) (a : Spacing) :
    place c a Placement.empty = Placement.empty :=
  Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))

theorem stack_zero {x : Fin k → Family} (hx : ∀ i, x i = Placement.empty) :
    stack x = Placement.empty := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stack,hx,Full.empty_join]
    exact ih fun i => hx i.succ

theorem stack_slot {x : Fin k → Family} (i : Fin k) (hx : ∀ j, j ≠ i → x j = Placement.empty) :
    stack x = x i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [stack,stack_zero (fun j => hx j.succ j.succ_ne_zero)]
      exact Local.Point.stack_one (fun _ => x 0)
    | succ i =>
      rw [stack,hx _ i.succ_ne_zero.symm,Full.empty_join]
      exact ih i fun j hj => hx _ ((Fin.succ_injective _).ne hj)

def single (i : Fin k) : Layout F q u 1 where
  center _ := L.center i
  scale _ := L.scale i
  small _ := L.small i
  period _ := L.period i
  inside _ := L.inside i
  apart i j h := (h (Subsingleton.elim i j)).elim

theorem product_zero :
    L.product η hA hq (fun _ => vacuum F q η) = vacuum F u η := by
  change L.product η hA hq (fun _ => point η (blank F q)) = _
  rw [L.product_point η hA hq (fun _ => blank F q)]
  refine congrArg (point η) (Subtype.ext (stack_zero fun i => ?_))
  exact vacant _ _

theorem unary (R : Layout F q u 1) (t : Table.Map (Flow.Slot.Local F u)) :
    Initial.Tested (fun x => N.eval _ (R.product η hA hq (fun _ => x)) t) := by
  have he (x : Mass F q) : Function.update (fun _ : Fin 1 => (0 : Mass F q)) 0 x =
      (fun _ => x) := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  have ht := Initial.product_tested R η hA hq (fun _ => 0) 0 t
  simp only [he] at ht
  exact ht

theorem product_one (i : Fin k) (x : Mass F q) :
    L.product η hA hq (Function.update (fun _ => vacuum F q η) i x) =
      (single L i).product η hA hq (fun _ => x) := by
  refine N.ext fun t => ?_
  refine congrFun ((Initial.product_tested L η hA hq (fun _ => vacuum F q η) i t).ext_point η
    (unary η hA hq (single L i) t) ?_) x
  intro w
  let z := Function.update (fun _ : Fin k => blank F q) i w
  have he : Function.update (fun _ => vacuum F q η) i (point η w) =
      fun j => point η (z j) := by
    funext j
    by_cases hj : j = i
    · rw [hj,Function.update_self]
      simp [z]
    rw [Function.update_of_ne hj]
    unfold z
    rw [Function.update_of_ne hj]
    rfl
  have hz : L.assemble z = (single L i).assemble (fun _ => w) := by
    refine Subtype.ext ?_
    change stack (L.families z) = stack _
    rw [stack_slot i,Local.Point.stack_one]
    · rw [Layout.families,show z i = w from Function.update_self ..]
      rfl
    intro j hj
    rw [Layout.families,show z j = blank F q from Function.update_of_ne hj ..]
    exact vacant _ _
  rw [he,L.product_point,(single L i).product_point η hA hq (fun _ => w),hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end
