module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pack

/-! Evaluate the inverse and the original at the two actual retained tables in the common pressure algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Slot (Local Mass)
open Pressure.Convolution (project)
open Observe (Account)
open QFTInfra.Foundation (Point)
open Quote (fineLoss fineLoss_pos)
open Mixed.Magnetic (mark)
open scoped Classical

variable {κ : Type} [Fintype κ] {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u s U r C A Δ ξ B P ζ : ℝ} {c : Point 2} {M : Projection.Registration.Model F}
    {t : Mark.Book κ} {η θ : Wide} {hζ : 0 < ζ}
    {p : Grade.Raw l t η C A Δ} {v : Lens.View F c r}

open Occupied.Mirror (pack)
open Acceleration.Support (Space toSlot)
open Finset

variable {V : Finset Site} (ℓ : ℕ)
    (hA : 1 ≤ G.protect) (hu : (Slot.scale G ℓ).val/2 < 1/2)
    (L : Layout G ((Slot.scale G ℓ).val/2) b V.card)
    {ψ : Mass G b →L[ℝ] Mass G b →L[ℝ] ℝ} {Z : Set (Point 2)} {D : ℝ}

local notation "r₀" => Subtype.val (Slot.scale G ℓ)
local notation "E₀" => Space G (r₀/2) r₀ {0}
local notation "X₀" => pack ℓ θ hA hu L

theorem Priced.joint_pack (h : Priced l θ G b M) (a : Account p v M s U B ζ hζ)
    (hU : 0 < U) (hZ : ∀ z ∈ Z, margin F U r ≤ ‖z-c‖)
    (hL : Occupied.Exterior.Inside Z D L)
    (h₁ : ∀ z, Tested (ψ.flip z)) (h₂ : ∀ z, Tested (ψ z))
    (he : ∀ x y, ψ (Slot.point θ x) (Slot.point θ y) = row p v (margin F U r) (x,y))
    (X Y : ↥V → E₀) :
    h.joint a (X₀ X) (X₀ Y) = ψ (X₀ X) (X₀ Y) :=
  (h.joint_layout (hA := hA) (hu := hu) a hU hZ hL hL h₁ h₂ he
    (fun i => toSlot r₀ (X (V.equivFin.symm i)))
    (fun i => toSlot r₀ (Y (V.equivFin.symm i)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
