module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Integrate

/-! Sum the complete child assignment in the order used by the retained, active and free output words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000

open Letter.Period.Magnetic.Report (zone)
variable {I : Type} [Fintype I] [DecidableEq I] {F : I → Finset Site} {C : Type} [Fintype C]
    {G : Type} [AddCommMonoid G]

abbrev View (C : Type) (X : Finset Site) (F : I → Finset Site) (J : Finset (Grid m))
    (Y : Finset Site) :=
  ∀ i, Words C (Roster.ticket X F (Roster.ordinary J Y) i)

def collect (f : Words C X → (∀ i, Words C (F i)) → (↥Y → ↥J → C) → G)
    (z : View C X F J Y) : G :=
  f (z none) (fun i => z (some (.inl i)))
    (privateArray J Y C (fun j => z (some (.inr j))))

theorem sum_view (f : Words C X → (∀ i, Words C (F i)) → (↥Y → ↥J → C) → G) :
    ∑ z : View C X F J Y, collect f z = ∑ x, ∑ y, ∑ w, f x y w := by
  let e := Roster.unroll X F (Roster.ordinary J Y) C
  have hh := Fintype.sum_equiv e (collect f)
    (fun z => f z.1 z.2.1 (privateArray J Y C z.2.2)) (fun _ => rfl)
  refine hh.trans ((Fintype.sum_prod_type _).trans (sum_congr rfl fun x _ => ?_))
  refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun y _ => ?_)
  exact (privateArray J Y C).sum_comp (f x y)

theorem transfer_view (f q : Words C X → (∀ i, Words C (F i)) → (↥Y → ↥J → C) → ℝ) :
    (∑ z : View C X F J Y, collect q z * collect f z) =
      ∑ x, ∑ y, ∑ w, q x y w * f x y w :=
  sum_view (fun x y w => q x y w * f x y w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
