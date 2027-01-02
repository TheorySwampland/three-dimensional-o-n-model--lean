module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Vacuum

/-! The subdomain evaluation uses precisely the same physical observation with all omitted positions filled by the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Support (Space Fiber)
open Precision.Circuit
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ : Wide} {o : F.Tables}
    {r u : ℝ} {X V : Finset Site}

def pad (θ : Wide) (X : Finset Site) (p : ↥X → Space F (r/2) r {0}) (z : Site) :=
  if hz : z ∈ X then p ⟨z,hz⟩ else blank F θ r

set_option maxHeartbeats 1350000 in
theorem padded {T : Table.Map (Fiber F u r X)} {Z : Table.Map (Fiber F u r V)}
    (hr : 0 < r) (hu : r/2 ≤ u) (hA : 1 ≤ F.protect) (hs : r/2 < 1/2)
    (hx : X ⊆ V) (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Exterior.Reading θ o Placement.empty ((N.eval _).flip T))
    (hz : Exterior.Reading θ o Placement.empty ((N.eval _).flip Z))
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space F (r/2) r {0}) ℝ}
    (ho : Displays θ Z O) (p : ↥X → Space F (r/2) r {0}) :
    sectionMap hr hu hA hs θ T p = O (fun i => pad θ X p i.val) := by
  let q := pad θ X p
  have ha := Arranged.layout θ q X.equivFin.symm hr hu hA hs
  have hb := Arranged.layout θ q X.equivFin.symm hr le_rfl hA hs
  obtain ⟨y,hy,he⟩ := vacancy (X := V \ X) hr hA hs q
    (fun i hi => dite_eq_right (mem_sdiff.mp hi).2)
  have hdis : Disjoint X (V \ X) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  have hjoin : X ∪ (V \ X) = V := union_sdiff_of_subset hx
  have hv := hb.glue he hdis hjoin (room hr hu hx)
  have hq : (fun i : ↥X => q i.val) = p := by
    funext i
    exact dite_eq_left i.property
  have hh := section_displays hr hu hA hs hi ht q _ ha
  rw [hq] at hh
  exact hh.symm.trans ((attach hr hu hx hi ht hz ha hb y hy).trans (ho q _ hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
