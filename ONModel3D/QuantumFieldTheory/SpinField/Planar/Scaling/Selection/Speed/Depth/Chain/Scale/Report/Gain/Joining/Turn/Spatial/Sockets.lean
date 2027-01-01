module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Mixed

/-! Compress all fitted colors against a mixed cover. Each open slot has a remote test after the pullback. -/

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
open Letter.Period.Magnetic.Initial.Window (shrink reduced shrink_point shrink_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Placement (place)
open Function (update update_self update_of_ne)
variable {γ : ℝ} {θ : Wide} (h : Slot.Room F u θ γ) (k : ℕ)
    (L T : Layout F u v n)
open Letter.Period.Magnetic.Initial (projected)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Substitute)
open Calibration.Symmetry
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
variable {W : Flow.Family} (hw : Cube.Cover F v W) (hv : v < 1/2)
    (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
local notation "pair" => Slot.pairing h.fit.one hv θ W o (F.slice o θ.width)
local notation "innerPair" => Slot.pairing h.fit.one h.upper θ
variable {Δ σ : ℝ} {R : Letter.Period.Magnetic.Report.Replacement F u Δ σ}
    (hs : Substitute h o R)
    (Z : Fin 2 → Mass F u) (hz : Mark.Orbit.project Z = Z)
include hw hi hs hz
theorem mixed_many (hc : ∀ j, Letter.Period.Magnetic.Recovery.Full.Open L j)
    (c : Fin n → Fin 2) :
    pair (L.product θ h.fit.one h.upper (shrink h k ∘ (Z ∘ c))) =
      pair (L.product θ h.fit.one h.upper (fun i => projected R Z (c i) k)) := by
  let P := (pair).compContinuousMultilinearMap (L.product θ h.fit.one h.upper)
  refine Chart.replace_all P (shrink h k ∘ (Z ∘ c)) (fun j => projected R Z (c j) k)
    fun Y j => ?_
  have ht : Separate (F := F) (u := u) (n := n) (fun x : Fin n → Mass F u =>
      pair (L.product θ h.fit.one h.upper x)) :=
    fun x i => product_tested L θ h.fit.one h.upper x i
      (Slot.readAt h.fit.one hv θ W o (F.slice o θ.width))
  refine mixed θ j _ _ ht ht (fun x => ?_) Y
  refine (mixed_input h.fit.one h.upper L hw hv o hi j x _).trans ?_
  exact (hs _ (Cube.socket_remote L x j h.fit.one hw (hc j)) Z hz (c j) k).trans
    (mixed_input h.fit.one h.upper L hw hv o hi j x _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
