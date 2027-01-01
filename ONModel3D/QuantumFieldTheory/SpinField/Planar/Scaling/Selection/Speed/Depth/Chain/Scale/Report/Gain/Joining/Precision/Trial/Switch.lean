module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Socket

/-! When the socket is remote, the calibrated one-leg identity
holds with arbitrary masses in every other slot. -/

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
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes socket_exterior socket_remote)
variable {W : Flow.Family} (hw : Exterior F v W) (hv : v < 1/2)
    (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
local notation "pair" => Slot.pairing h.fit.one hv θ W o (F.slice o θ.width)
local notation "innerPair" => Slot.pairing h.fit.one h.upper θ
variable {Δ σ : ℝ} {R : Letter.Period.Magnetic.Report.Replacement F u Δ σ}
    (hs : Substitute h o R)
    (Z : Fin 2 → Mass F u) (hz : Mark.Orbit.project Z = Z)
include hw hi hs hz

theorem switch (j : Fin n) (hj : Letter.Period.Magnetic.Recovery.Full.Open L j)
    (a : Fin 2) (Y : Fin n → Mass F u) :
    pair (L.product θ h.fit.one h.upper (Function.update Y j (shrink h k (Z a)))) =
      pair (L.product θ h.fit.one h.upper (Function.update Y j (projected R Z a k))) := by
  have ht : Separate (F := F) (u := u) (n := n) (fun x : Fin n → Mass F u =>
      pair (L.product θ h.fit.one h.upper x)) :=
    fun x i => product_tested L θ h.fit.one h.upper x i
      (Slot.readAt h.fit.one hv θ W o (F.slice o θ.width))
  refine mixed θ j _ _ ht ht (fun x => ?_) Y
  refine (one_input h.fit.one h.upper L hw hv o hi j x _).trans ?_
  exact (hs _ (socket_remote L x j h.fit.one hw hj) Z hz a k).trans
    (one_input h.fit.one h.upper L hw hv o hi j x _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
