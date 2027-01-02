module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Assigned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph

/-! Restricting the support sum is exactly the same as cropping both the input and the evolution. All tests stay on the original ambient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {B C K u r : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    (T : Tilt A) (col : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r T.zone η θ B C K)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r T.zone))
    {U X : Finset Site} (hU : U ⊆ T.zone) (V : Finset Site)

variable (t : ℝ) (f : Table.Map (Label.State I Z F u r T.zone))

def onRegion (U : Finset Site) :=
  ∑ X ∈ U.powerset,
    N.eval _ (unmarkedGraph T col z P ha hb (T.zone \ V) t X) f

theorem row_crop (hX : X ⊆ U) (n : ℕ) :
    row T col z P ha hb (T.zone \ V) t X n =
      ((d.tighten ha hb).trim U hU).activation
        (atoms T 1 (U \ V) (spread T (col.source I z T.zone)) t)
        tracked measurable_tracked X n := by
  refine (d.tighten ha hb).restricted_activation hU hX ?_
    (narrower (Route.Trace.closed P) ha hb) measurable_tracked n
  have h : (T.zone \ V) ∩ U = U \ V := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨hx,hu⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨hu,(mem_sdiff.mp hx).2⟩
    intro i hi
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hU hu,hn⟩,hu⟩
  rw [← h]
  exact Route.Trace.restrict_atoms (f := 1) (Y := U) (t := t)
    (source_presented col I z T P (show T.zone \ V ⊆ T.zone from sdiff_subset)).on_set

theorem onRegion_subdomain :
    onRegion T col z P ha hb V t f U =
      ∑ X ∈ U.powerset, N.eval _ (N.reindex forget measurable_forget
        (∑' j, t^j • ((d.tighten ha hb).trim U hU).activation
          (atoms T 1 (U \ V) (spread T (col.source I z T.zone)) t)
          tracked measurable_tracked X j)) f := by
  refine sum_congr rfl fun X hX => ?_
  simp only [unmarkedGraph,row_crop T col z P ha hb d hU V t (mem_powerset.mp hX)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
