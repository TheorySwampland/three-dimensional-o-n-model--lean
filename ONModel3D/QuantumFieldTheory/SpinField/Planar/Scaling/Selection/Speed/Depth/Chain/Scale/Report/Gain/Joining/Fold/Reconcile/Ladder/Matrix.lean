module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Read

/-! Sum the unweighted readings only after each pair of labels has been evaluated. Both endpoint projections retain their original orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder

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

open Relay (pairing)

private theorem swap {Ω : Type} [Fintype Ω] (Q : Model Ω) (x y : Ω → Direction) :
    pairing Q x y = pairing Q y x := congrArg Q.law (mul_comm x y)

def matrix (i l : ℕ) : Matrix κ κ Direction :=
  Matrix.of fun a c => ∑ z : Y × Y,
    (F.ends.left a z.1 * F.ends.right c z.2) • raw h Q f g i l z.1 z.2

theorem arm (he : F.ends = b.ends) (hi : i < n) (hl : i+l ≤ n) (a c : κ) :
    (S).arm ((S).outside (i+l) a) i (i+l) c = matrix h Q f g i l a c := by
  rw [Relay.System.arm,Endpoint.system_inside h Q f g he hi,
    Endpoint.system_outside h Q f g he hl,swap,Endpoint.rear,map_sum,matrix,
    Matrix.of_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul,smul_eq_mul,swap,Endpoint.front,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,PowerSeries.smul_eq_C_mul,map_mul,mul_assoc]
  rfl

theorem gram (he : F.ends = b.ends) (hi : i < n) :
    matrix h Q f g i 0 = Matrix.of fun a c => Q.law ((S).outside i a * (S).inside i c) := by
  refine Matrix.ext fun a c => ?_
  rw [← arm h Q f g he hi hi.le,Nat.add_zero,Relay.System.arm,
    (S).transfer_empty (Nat.le_succ i),LinearMap.id_apply]
  rfl

theorem inverse (he : F.ends = b.ends) (hi : i < n) (a c : κ) :
    (S).inverse i a c = Arm.inverse (matrix h Q f g i 0) a c := by
  rw [gram h Q f g he hi]
  exact Endpoint.system_inverse h Q f g hi a c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder
end
