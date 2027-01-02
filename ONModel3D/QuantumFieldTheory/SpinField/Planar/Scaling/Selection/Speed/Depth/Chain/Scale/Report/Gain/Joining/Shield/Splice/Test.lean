module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Attach

/-! Extend a test by zero to the auxiliary grid. Its value there still depends only on the finite set of items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}
open Transfer (amount)
open Diamond (Natural Linked)
open Scaling.Selection.Letter.Period.Magnetic (N)
variable {a : Wide} {c : ℝ}
    {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}

theorem retained (hw : Carrier F u r X w)
    (hz : Carrier F s r' B z) (he : nodes z = nodes w) : Carrier F u r X z := by
  refine ⟨hz.1,hz.2.1,fun j => ?_⟩
  have hj : z.2 j ∈ nodes w := he ▸ (mem_nodes.mpr ⟨j,rfl⟩ : z.2 j ∈ nodes z)
  obtain ⟨k,hk⟩ := mem_nodes.mp hj
  rw [← hk]
  exact hw.2.2 k

theorem natural (h : Symmetric a Q) (x : Site) :
    Natural F s r' C (Component.paid a Q x) := by
  intro w z hw hz he
  by_cases hx : Carrier F u r U w
  · exact h x _ _ hx (retained hx hz he.symm) he
  have hy : ¬ Carrier F u r U z := fun h' => hx (retained h' hw he)
  rw [Component.paid,Component.paid,dite_eq_right hx,dite_eq_right hy]

structure Test (s r' : ℝ) (B C : Finset Site) (a : Wide) (p : Flow.Family)
    (P : Table.Map (Site × Fiber F u r X)) (Q : Table.Map (Site × Fiber F u r U)) : Prop where
  symmetric : ∀ y, Natural F s r' C (Component.paid a Q y)
  link : ∀ x y, Linked F s r' B C p 1 (Component.paid a P x) (Component.paid a Q y)

theorem Test.net (h : Test s r' B C a p P Q) (hf : Fit F) (c : ℝ) (x : Site) :
    Natural F s r' C (Component.net c a Q x) := by
  intro w z hw hz he
  rw [Component.net,Component.net,h.symmetric x _ _ hw hz he,amount_eq hf hw.1 hz.1 he c]

theorem Test.linked (h : Test s r' B C a p P Q) (hs : Side F s r' B C p)
    (hf : Fit F) (x y : Site) (c : ℝ) :
    Linked F s r' B C p (1 / Transfer.amount c p)
      (Component.net c a P x) (Component.net c a Q y) := by
  intro w z hw hz he
  rw [Component.net,Component.net,h.link x y _ _ hw hz he,hs.priced hf hw hz he c,
    mul_comm (Transfer.amount c w),div_mul_div_comm]

def fixed (f : Table.Map (Fiber F u r X)) : Table.Map (Site × Fiber F u r X) :=
  N.pre Prod.snd measurable_snd f

theorem fixed_apply (f : Table.Map (Fiber F u r X)) (i : Site) (w : Fiber F u r X) :
    fixed f (i,w) = f w := N.pre_apply ..

def held (i : Site) (Q : Table.Map (Site × Fiber F u r U)) :
    Table.Map (Site × Fiber F u r U) :=
  N.pre (fun z : Site × Fiber F u r U => (i,z.2)) (measurable_const.prodMk measurable_snd) Q

theorem held_apply (i : Site) (Q : Table.Map (Site × Fiber F u r U))
    (x : Site) (y : Fiber F u r U) : held i Q (x,y) = Q (i,y) := N.pre_apply ..

theorem held_price (i : Site) (Q : Table.Map (Site × Fiber F u r U)) (x : Site) :
    Component.paid a (held i Q) x = Component.paid a Q i := by
  funext y
  rw [Component.paid,Component.paid]
  split
  · rw [held_apply]
  rfl

theorem symmetric_held (h : Symmetric a Q) (i : Site) : Symmetric a (held i Q) := by
  intro x
  rw [held_price]
  exact h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
