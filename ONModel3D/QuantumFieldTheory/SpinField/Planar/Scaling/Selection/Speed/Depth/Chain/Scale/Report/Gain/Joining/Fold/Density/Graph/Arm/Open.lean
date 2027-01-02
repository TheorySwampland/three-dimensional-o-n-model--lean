module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Transfer

/-! The arm begins with a single measured front and applies exactly
the intervening marks. Its centered and uncentered readings use the
same linear functional, without any normalization of its total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark TreeJet Finset
open WordJet (Direction)
open Critical (Spacing)
open Reconcile
open scoped Classical

variable {Ω : Type} [Fintype Ω]

theorem place_center (Q : Model Ω) (V : Leg → Ω → Direction) (X : Space Direction) :
    place V (X - reader Q V X • (1 : Space Direction)) =
      place V X - fun _ => Q.law (place V X) := by
  rw [map_sub,map_smul,map_one,reader_apply]
  refine congrArg (_ - ·) (funext fun z => ?_)
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {b : Book κ} {S : Relay.System Ω κ} {V : Leg → Ω → Direction}
    {q : Sphere} {i n : ℕ} {B : Spacing}

local notation "L" => reader S.law V

theorem pairing_packet (h : ∀ j < n, Realized b S V (Book.sphere B q j) (i+j))
    (X Y : Space Direction) :
    Relay.pairing S.law (place V X) (S.transfer i (i+n) (place V Y)) =
      L (X * Dynamic.packet b L (Dynamic.dual b L) B q Y n) := by
  rw [reader_apply,map_mul,transfer h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
