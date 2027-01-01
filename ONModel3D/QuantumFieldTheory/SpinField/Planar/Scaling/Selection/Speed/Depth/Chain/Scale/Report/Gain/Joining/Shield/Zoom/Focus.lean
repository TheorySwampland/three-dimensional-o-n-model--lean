module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Depends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Portion

/-! Intersections of the remaining registers with the active rows
suffice at each stage. The parent array itself remains unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (daughter below below_self below_closed indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (live first_live child_live nodeDecidable)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m r j l : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {i u : ↥L.nodes} {d : ↥(box m)}

open UniqueCFT.Report (Law)
open Frontier.Letter.Physical.TreeLaw (Rules chain stops)
open Frontier (Ordered)
open Carrier.Spin (Central)
variable {B : Type} [Fintype B] (q : Law B) (K : Rules B m)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
    {S : Finset ↥L.nodes}

open Frontier.Letter.Physical.TreeLaw (later later_uses registers future layer channels
  children plug rest portion channels_same)

def focus (A : Finset L.Index) (r j : ℕ) := registers A j ∩ activeNodes A r

theorem later_focus (h : ∀ j, Central m r (K j)) (j : ℕ) :
    Ordered.Uses (focus A r j) (later q K ha g j) := by
  have hu : Ordered.Uses (activeNodes A r) (later q K ha g j) :=
    local_eval q K h _ (uses_targets ha g)
  intro x y he
  let w := fun i => if i ∈ activeNodes A r then x i else y i
  refine (hu x w (fun _ hi => (ite_eq_left hi).symm)).trans
    (later_uses q K ha g j w y ?_)
  intro i hi
  by_cases hh : i ∈ activeNodes A r
  · exact (ite_eq_left hh).trans (he i (mem_inter.mpr ⟨hi,hh⟩))
  exact ite_eq_right hh

theorem rest_active (h : ∀ j, Central m r (K j)) (j : ℕ) (S : Finset ↥L.nodes) :
    Ordered.Uses (activeNodes A r) (rest q K ha g j S) :=
  local_eval q K h _ (uses_targets ha g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
