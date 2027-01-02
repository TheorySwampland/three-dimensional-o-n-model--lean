module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Local

/-! Read a corrected channel from the fine letters of its own group, including the retained block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words Ledger pull retained far)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000
variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

local notation "M₀" => target m M p
local notation "R₀" => retained J Z p v
local notation "C₀" => vacant A (target m M p) T
local notation "D₀" => together p c v w
local notation "I₀" => Roster.line J Z p c v w
local notation "E₀" => labels H U
open Calibration.Parent (Central)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (zone)
open Roster (coreSites)
open Regroup (discarded)

variable {C : Type} [Fintype C] (pad : C) (P L : Site → Word C m → Law C)
    (a : Words C A) (x : Words C U)
    (hP : ∀ y ∈ A, Central J (P y)) (hL : ∀ y ∈ A, Central J (L y))

def retain (J : Finset (Grid m)) (x : Words C (retained J Z p v)) (a : Words C M₀) :=
  Regroup.active (Roster.pay pad P a x) (Roster.pay pad L a x) M₀ (discarded m p v.val)

theorem site (hX : X ⊆ U) (hc : coreSites J Y ⊆ X) (hY : Y ⊆ A)
    {y : Site} (hy : y ∈ Y) (hk : Central J (P y)) :
    Roster.pay pad P a x y = Roster.pay pad P (Roster.pull hY a) (Roster.pull hX x) y := by
  rw [Roster.pay_sub pad P a x hX hc hy hk]
  unfold Roster.pay
  rw [Roster.get_mem _ _ (hY hy),Roster.get_mem _ _ hy]
  rfl

include s hp hP hL in
theorem actual_near :
    Regroup.active (Roster.pay pad P a x) (Roster.pay pad L a x) M₀ (discarded m p v.val) =
    retain v pad P L J (Roster.pull (s.local_sites hp v J) x) (Roster.pull (s.next hp) a) := by
  have hc : coreSites J M₀ ⊆ R₀ := subset_union_right.trans subset_union_right
  refine prod_congr rfl fun y hy => ?_
  rw [site pad P a x (s.local_sites hp v J) hc (s.next hp) hy (hP y (s.next hp hy)),
    site pad L a x (s.local_sites hp v J) hc (s.next hp) hy (hL y (s.next hp hy))]

include ht hP hL in
theorem actual_far (i : ↥T) (hX : far J c w i ⊆ U) :
    Regroup.active (Roster.pay pad P a x) (Roster.pay pad L a x) i.val (discarded m (c i).val (w i).val) =
      Regroup.active (Roster.pay pad P a (Roster.pull hX x)) (Roster.pay pad L a (Roster.pull hX x)) i.val
        (discarded m (c i).val (w i).val) := by
  have hc : coreSites J i.val ⊆ far J c w i := by rw [Roster.far_eq]; exact subset_union_right
  have hy : i.val ⊆ A := (Register.subset_support i.property).trans (Board.active_inside ht)
  refine prod_congr rfl fun y h => ?_
  rw [Roster.pay_sub pad P a x hX hc h (hP y (hy h)),Roster.pay_sub pad L a x hX hc h (hL y (hy h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
