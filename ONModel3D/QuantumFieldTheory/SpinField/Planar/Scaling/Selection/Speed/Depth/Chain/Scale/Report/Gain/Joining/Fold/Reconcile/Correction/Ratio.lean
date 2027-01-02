module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Volume

/-! The factor in the physical arm spans exactly the difference of the two wall indices. The Gram entry uses the same lower index as the incident arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

open Critical Reference
open Relay.Layout (level mark Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)

variable {A : Type} [Fintype A] {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

open Flow.Mark (Leg Space)
open Flow.Slot (shrinkBy)
open Reconcile.Endpoint (measured read)
open Location (assign known)
variable [DecidableEq κ] {d a : Spacing} {l : ℕ}

local notation "S" => h.system Q f g
local notation "Y" => Fin F.ends.count
local notation "P" => Endpoint.length F

theorem term (he : F.ends = b.ends) (hi : i+(l+1) = n) (a c : κ) :
    (S).term B ((S).outside n a) i n c =
      ((((F.ratio.val^3)^(l+1) : ℝ) • weighted F.ends (Ladder.raw h Q f g i (l+1))) *
        Matrix.of ((S).inverse i)) a c := by
  have ht : i < n := by omega
  have ha (z : κ) := Ladder.arm h Q f g he ht hi.le a z
  rw [Relay.System.term,show n-i = l+1 by omega,pow_mul,Matrix.smul_mul,Matrix.smul_apply,
    PowerSeries.smul_eq_C_mul,h.plan.ratio,Relay.System.bridge,Matrix.mul_apply]
  refine congrArg (_ * ·) (sum_congr rfl fun z _ => ?_)
  have hz := ha z
  rw [hi] at hz
  rw [hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
