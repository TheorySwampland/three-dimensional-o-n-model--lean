module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Observed

/-! Isolated singletons only require the first-order bound on the prepared pair. Every other entry uses the order of its own support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Acceleration
open Turn.Draw (choices Covers selected output Mark)
open Acceleration.Register (Packet size Geometry Isolated)
open Acceleration.Cluster (Scheme entry site cast_norm)
open Acceleration.Bundle (Pair Activity view)
open Network Network.Flow
open scoped Topology

variable {κ : Type} {F : Frame κ} {u r H δ q : ℝ}
    {a m : ℕ} {η : Wide} {X Y : Finset Site} {D S : Finset (Finset Site)}
    {f : ℝ → Pair F u r} {g : Scheme F u r H δ m a}

theorem entry_order (h₀ : AtLeast 1 f)
    (h : AtLeast X.card (fun t => view F u r (q^2) X (f t).1)) :
    AtLeast X.card (fun t => entry F u r q m H D X (f t)) := by
  by_cases hh : Isolated m H D X
  · rw [hh.1]
    exact h₀.linear _
  refine h.congr (Eventually.of_forall fun t => ?_)
  rw [Acceleration.Cluster.entry,dite_eq_right hh,cast_norm]
  rfl

theorem merge_order (g : Scheme F u r H δ m a) (η : Wide) (q : ℝ)
    (hD : Packet H D) (v : Mark D) (h₀ : AtLeast 1 f)
    (h : ∀ X ∈ D, AtLeast X.card (fun t => view F u r (q^2) X (f t).1)) :
    AtLeast (size D) (fun t => Turn.Draw.merge g η hD v q (fun _ => f t)) := by
  have he (i : Fin D.card) : AtLeast (site hD i).card
      (fun t => entry F u r q m H D (site hD i) (f t)) :=
    entry_order h₀ (h _ (hD.enumerate i).property)
  rw [← Acceleration.Cluster.size_eq hD]
  exact (AtLeast.product he ((Turn.Draw.placement g hD v).product η g.protect g.small)).linear
    (Bundle.extend F r g.room _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
