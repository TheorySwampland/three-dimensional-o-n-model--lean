module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Nest

/-! A component avoiding every pin can be given the untouched private label. Its charged columns and all occupied sites are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (localAtoms wordSlope row unmarkedGraph)
open Shield.Zoom (Columns)
open Translation (Tilt)
open scoped Classical Topology

variable {κ I Z A : Type} {F : Frame κ} {u r B C K B₁ C₁ K₁ : ℝ}
    {X Y M U V : Finset Site} {η b θ : Wide}
    (z : Z)

set_option maxHeartbeats 900000

def fill (I : Type) (z : Z) (w : State Empty Z F u r X) : State I Z F u r X :=
  (Label.start z,w.2)

theorem measurable_fill (I : Type) : Measurable (fill (F := F) (u := u) (r := r) (X := X) I z) :=
  measurable_const.prodMk measurable_snd

theorem fill_nest (I : Type) (hx : X ⊆ Y) (w : State Empty Z F u r X) :
    nest hx (fill I z w) = fill I z (nest hx w) := rfl

theorem fill_source (I : Type) (b₀ : Columns A F u r θ) (hx : Y ⊆ X) (p : ↥Y → A) :
    b₀.source I z X Y p = N.reindex (fill I z) (measurable_fill z I)
      (b₀.source Empty z X Y p) := by
  rw [Columns.source,dite_eq_left hx,Columns.source,dite_eq_left hx,N.reindex_comp]
  rfl

theorem fill_atoms (I : Type) [Fintype A] (b₀ : Columns A F u r θ)
    (h : U ∩ X = V ∩ X) (v : Site → A → ℝ) (n : ℕ) :
    localAtoms b₀ I z X v U n = N.reindex (fill I z) (measurable_fill z I)
      (localAtoms b₀ Empty z X v V n) := by
  rw [localAtoms,localAtoms,h,map_sum]
  refine sum_congr rfl fun Y hY => ?_
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul,fill_source z I b₀ ((mem_powersetCard.mp hY).1.trans inter_subset_right)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant
end
