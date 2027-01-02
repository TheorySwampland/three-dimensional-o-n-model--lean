module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Row

/-! The two routed terminal tests agree with the exact price and sign at a matched old point or a new site, including the common exterior case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Finset Network Network.Flow Network.Flow.Room MeasureTheory
open Network.Flow.Mark.Tree (nodes)
open Recovery.Letter.Restart.Symmetry (Group3 site embed_site point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber Carrier)
open Acceleration.Start
open Precision.Seed (Bare)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r v : ℝ} {X Y : Finset Site} {g : Group3}
    (hf : Fit F) (hr : 0 < r) (hv : u+v ≤ r) (w : Fiber F u r X) (w' : Fiber F u r Y)
    (he : (nodes w.val).image (Cube.item g) = nodes w'.val)
    (e : X.image (site g.1) = Y)
open Turn.Rigid (turning masked Covariant row_net)
open Turn.Seed (Match RowTest)
open Scaling.Selection.Letter.Period.Magnetic (N)
variable {x : Token F u r X} {y : Token F u r Y}
    {f : Table.Map (Site × Fiber F u r X)} {f' : Table.Map (Site × Fiber F u r Y)}
    {a : Wide} (hx : Match g x y) (ht : RowTest a g x y f f')

theorem net_directed (X : Finset Site) (a : Wide) (c : ℝ) (i k : Site)
    (f : Table.Map (Site × Fiber F u r X)) :
    net c a (Bare.directed X k f) i = net c a f (if i ∈ X then i else k) := by
  funext p
  rw [net,net,paid,paid]
  split
  · rw [Bare.directed_at]
  rfl

include hf e hx ht in
theorem routed (c : ℝ) (k : Site) (i j : Site)
    (hm : j = site g.1 i ∨ j ∉ Y ∧ i ∉ X) :
    Turn.Rigid.Covariant (turning g) F u r X Y
      (net c a (Bare.directed X k (Turn.Rigid.masked x f)) i)
      (net c a (Bare.directed Y (site g.1 k) (Turn.Rigid.masked y f')) j) := by
  rw [net_directed,net_directed]
  rcases hm with rfl|⟨hj,hi⟩
  · have he : site g.1 i ∈ Y ↔ i ∈ X := by
      rw [← e]
      rw [Finset.mem_image]
      simp only [(site g.1).injective.eq_iff,exists_eq_right]
    by_cases hi : i ∈ X
    · rw [ite_eq_left hi,ite_eq_left (he.mpr hi)]
      exact row_net e hx ht hf c i
    rw [ite_eq_right hi,ite_eq_right (mt he.mp hi)]
    exact row_net e hx ht hf c k
  rw [ite_eq_right hj,ite_eq_right hi]
  exact row_net e hx ht hf c k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
