module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Check
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Clip

/-! A retained exterior may be multiplied by a separated new cluster. Both the chart constraints and clearance from the fixed middle graph are tested one letter at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Patch
open Spherical.Pressure.Convolution (inventory reorder_of_inventory)
open QFTInfra.Foundation (Point)
open Lens (View Away)
open Belt (Loose)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r R U : ℝ} {v : View F c r}
    {M : Spherical.Projection.Registration.Model F} {b : Bool} {J g h : Graph}

def Admitted (v : View F c r) (M : Spherical.Projection.Registration.Model F)
    (U : ℝ) (b : Bool) (J g : Graph) : Prop :=
  Away v M U 2 g ∧ Loose v M.guard U b J g

theorem Admitted.permute (hg : Admitted v M U b J g) (he : inventory g = inventory h) :
    Admitted v M U b J h := by
  refine ⟨admitted hg.1 he,?_⟩
  obtain ⟨e,hw⟩ := reorder_of_inventory he
  have h₁ i := congrArg Prod.fst (hw i)
  have h₂ i := congrArg Prod.snd (hw i)
  intro i j
  obtain ⟨k,rfl⟩ := e.surjective j
  simpa only [Belt.reach,Belt.site,Graph.place_perm e h₁ h₂] using hg.2 i k

set_option maxHeartbeats 700000 in
theorem Admitted.multiply (hg : Admitted v M U b J g) (hh : Admitted v M U b J h)
    (ha : Separated M g h) : Admitted v M U b J (union g h) := by
  have hx (k) : Admitted v M U b J (Patch.pair g h k) := by cases k; exact hg; exact hh
  refine ⟨⟨hg.1.full.union hh.1.full ha,?_,?_,two_pos,diameter v (union g h)⟩,?_⟩
  · intro i
    obtain ⟨⟨k,i⟩,rfl⟩ := (position (Patch.pair g h)).surjective i
    simp only [union,pool_final,pool_point]
    exact (hx k).1.clear i
  · intro i
    obtain ⟨⟨k,i⟩,rfl⟩ := (position (Patch.pair g h)).surjective i
    simp only [union,pool_point]
    exact (hx k).1.remote i
  intro i j
  obtain ⟨⟨k,j⟩,rfl⟩ := (position (Patch.pair g h)).surjective j
  simp only [Belt.site,Belt.reach,union,Patch.Cut.pool_place]
  exact (hx k).2 i j

theorem measurable_admitted {X : Type} [MeasurableSpace X]
    (v : View F c r) (M : Spherical.Projection.Registration.Model F) (U : ℝ) (b : Bool)
    {J g : X → Graph} (hJ : Measurable J) (hg : Measurable g) :
    MeasurableSet {x | Admitted v M U b (J x) (g x)} :=
  ((domain v M U).preimage hg).inter (check v M.guard U b hJ hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
