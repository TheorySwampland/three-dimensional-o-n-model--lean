module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Valid
import Mathlib.Tactic.Linarith

/-! The cutoff to admissible exterior graphs is a Borel predicate in the original chart coordinates. The common global radius is two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration
open QFTInfra.Foundation (Point)
open Lens (View Away depth)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U R : ℝ}
    {v : View F c r} {M : Spherical.Projection.Registration.Model F} {g : Graph}

theorem diameter (v : View F c r) (g : Graph) (i : Fin g.word.1) :
    dist (g.point i) (-v.axis) ≤ 2 := by
  refine (dist_le_norm_add_norm _ _).trans ?_
  rw [g.norm_point,norm_neg,v.norm_axis]
  norm_num

theorem spread (hg : Away v M U R g) : Away v M U 2 g :=
  ⟨hg.full,hg.clear,hg.remote,two_pos,diameter v g⟩

theorem domain (v : View F c r) (M : Spherical.Projection.Registration.Model F) (U : ℝ) :
    MeasurableSet {g : Graph | Away v M U 2 g} := by
  have he (g : Graph) : Away v M U 2 g ↔
      g.Protected M.guard F.ratio.val ∧ g.Internal M.guard F.ratio.val ∧
      F.Tuned g.word ∧
      (∀ i, (g.word.2 i).marks ≠ 0 → QFTInfra.Foundation.radius (g.word.2 i).center ≤ 2) ∧
      (∀ i, M.guard * g.finalScale F.ratio.val i ≤ 1 ∧
        M.guard * g.finalScale F.ratio.val i ≤ dist (g.point i) (-v.axis) ∧
        depth F U*r ≤ dist (g.point i) (-v.axis)) := by
    constructor
    · intro h
      exact ⟨h.full.safety,h.full.internal,h.full.tuned,h.full.small_center,
        fun i => ⟨h.full.small i,h.clear i,h.remote i⟩⟩
    rintro ⟨hp,hi,ht,hn,h⟩
    exact ⟨⟨⟨hp,hi,fun i => (h i).1⟩,ht,hn⟩,fun i => (h i).2.1,
      fun i => (h i).2.2,two_pos,diameter v g⟩
  simp only [he,Set.ofPred_and]
  refine (measurable_protected _ _).inter ((measurable_internal _ _).inter
    ((F.measurableSet_tuned.preimage Graph.measurable_word).inter
      (measurable_native.inter ?_)))
  apply Graph.measurable_pred
  intro n
  change MeasurableSet {x : Graph.Input n | ∀ i : Fin n,
    M.guard * (Graph.assemble n x).finalScale F.ratio.val i ≤ 1 ∧
    M.guard * (Graph.assemble n x).finalScale F.ratio.val i ≤
      dist ((Graph.assemble n x).point i) (-v.axis) ∧
    depth F U*r ≤ dist ((Graph.assemble n x).point i) (-v.axis)}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have ht := (Graph.measurable_final F.ratio.val i).const_mul M.guard
  have hd := (Graph.measurable_point i).dist (measurable_const (a := -v.axis))
  exact (measurableSet_le ht measurable_const).inter
    ((measurableSet_le ht hd).inter (measurableSet_le measurable_const hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
