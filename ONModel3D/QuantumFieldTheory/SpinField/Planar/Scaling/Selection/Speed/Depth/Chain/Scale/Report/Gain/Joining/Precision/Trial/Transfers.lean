module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Exterior

/-! Any replacement holding in each admissible exterior also
holds in each slot of an exterior product, with arbitrary normal
measures in all remaining slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket socket_exterior)
open Acceleration.Support (Space toSlot)
open Function (update update_self update_of_ne)

variable (θ : Wide) {V : Finset Site}
    (hA : 1 ≤ F.protect) (hu : (scale F ℓ).val/2 < 1/2)
    (o : F.Tables)
local notation "E" => Space F (r/2) r {0}

def Equivalent (a b : E) :=
  ∀ w : Flow.Family, Exterior F (r/2) w →
    against ℓ hA θ o hu w a = against ℓ hA θ o hu w b

variable (hv : v < 1/2) (L : Layout F ((scale F ℓ).val/2) v n)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    {W : Flow.Family} (hw : Exterior F v W)
local notation "φ" => Slot.pairing hA hv θ W o (F.slice o θ.width)

include hi hw in
theorem transfer {a b : E} (he : Equivalent ℓ θ hA hu o a b)
    (Y : Fin n → Mass F (r/2)) (i : Fin n) :
    φ (L.product θ hA hu (Function.update Y i (toSlot r a))) =
      φ (L.product θ hA hu (Function.update Y i (toSlot r b))) := by
  have hp : Separate (F := F) (u := r/2) (n := n)
      (fun y : Fin n → Mass F (r/2) => φ (L.product θ hA hu y)) :=
    fun y j => product_tested L θ hA hu y j (Slot.readAt hA hv θ W o (F.slice o θ.width))
  refine mixed θ i _ _ hp hp (fun x => ?_) Y
  refine (one_input hA hu L hw hv o hi i x _).trans ?_
  exact (he _ (socket_exterior L x i hA hw)).trans (one_input hA hu L hw hv o hi i x _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
