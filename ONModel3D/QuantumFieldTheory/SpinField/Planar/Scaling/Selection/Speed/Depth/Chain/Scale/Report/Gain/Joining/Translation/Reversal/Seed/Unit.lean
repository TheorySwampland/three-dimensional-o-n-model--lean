module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.ColumnPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Tracked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Background

/-! A zero-site column product is precisely the starting vacuum, including its graph price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Acceleration.Support (unit point)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open Translation (Tilt)
variable {A Z : Type} {u r C K : ℝ} (b₀ : Columns A F u r θ) (I : Type) (z : Z)

theorem placed_zero (p : ↥(∅ : Finset Site) → A) :
    b₀.placed ∅ p = point θ (unit F u r ∅) := by
  unfold Columns.placed
  let e := (Finset.equivFin (∅ : Finset Site)).symm
  let L := Acceleration.Start.layout F b₀.pos b₀.lower e
  have he : (fun i => b₀.column (p (e i))) =
      fun _ => point θ (unit F (r/2) r {0}) := by
    funext i
    exact Fin.elim0 i
  exact (congrArg (L.product θ b₀.protect b₀.small) he).trans
    ((L.product_point θ b₀.protect b₀.small (fun _ => unit F (r/2) r {0})).trans
      (congrArg (point θ) (Precision.Seed.assemble_unit L)))

theorem source_zero (X : Finset Site) :
    ∑ p, b₀.source I z X ∅ p = vacuum θ ((Label.start z,∅,unit F u r X) : State I Z F u r X) := by
  let p : ↥(∅ : Finset Site) → A := fun i => False.elim (notMem_empty _ i.property)
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · rw [Columns.source,dite_eq_left (empty_subset X),placed_zero,point,map_smul,N.reindex_dirac,
      show (unit F u r ∅).val = empty from rfl,price_empty]
    rfl
  intro q _ hq
  exact (hq (funext fun i => False.elim (notMem_empty _ i.property))).elim

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
