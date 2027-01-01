module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Display

/-! The assembled graph test allows one to change any single
word representative modulo its exterior readings. -/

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
variable (hv : v < 1/2) (L : Layout F ((scale F ℓ).val/2) v V.card)
    {W : Flow.Family}
local notation "φ" => Slot.pairing hA hv θ W o (F.slice o θ.width)

def Pass (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ) :=
  ∀ a b, Equivalent ℓ θ hA hu o a b → ∀ y x,
    O.toContinuousLinearMap y x a = O.toContinuousLinearMap y x b

theorem pass (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hw : Exterior F v W) :
    Pass ℓ θ hA hu o (display ℓ θ hA hu L φ) := by
  intro a b he y x
  rw [display_at,display_at]
  exact transfer ℓ θ hA hu o hv L hi hw he _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
