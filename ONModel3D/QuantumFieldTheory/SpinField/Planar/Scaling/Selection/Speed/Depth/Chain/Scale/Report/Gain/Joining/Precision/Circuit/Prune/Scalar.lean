module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Field

/-! Read the correction only on live parent letters and only from the child coordinates entering those parents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
variable [Fintype C] (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "L₀" => (fun _ : Site => K)
variable (w : Finset Site → ℝ)
    (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)

def scalar (J : Finset (Grid m)) (x : Words C (place J Z I p v)) (a : Words C M₀) :=
  if D₀ ⊆ I ∧ padded I pad a then
    (∏ S ∈ p.1, w S)⁻¹ *
      Regroup.active (Roster.pay pad P a x) (Roster.pay pad L₀ a x) I D₀
  else 0

include hI in
theorem scalar_reduced (x : Words C X₀) (a : Words C M₀) :
    scalar v pad P K w J x a =
      (∏ S ∈ p.1, w S)⁻¹ * reduced pad P K hI D₀ x a := by
  rw [scalar,reduced,row_sub pad P K x D₀ a hI]
  split
  · rfl
  rw [mul_zero]

include s hp hP hK in
theorem reduced_sub (x : Words C R₀) (a : Words C M₀) :
    reduced pad P K hI D₀ x a =
      reduced pad P K hI D₀ (Roster.pull (sub v hI J Z) x) a := by
  have h : coreSites J I ⊆ X₀ := subset_union_right.trans subset_union_right
  simp only [reduced]
  split
  · refine prod_congr rfl fun y hy => ?_
    rw [Roster.pay_sub pad P _ x (sub v hI J Z) h hy (hP _ (s.next hp (hI hy))),
      Roster.pay_sub pad L₀ _ x (sub v hI J Z) h hy hK]
  rfl

include s hp hP hK in
theorem projected (x : Words C R₀) (f : Words C M₀ → ℝ) (hf : Reads I f) :
    (∑ a, Arrival.scalar v pad P K w J x a * f a) =
      ∑ a, scalar v pad P K w J (Roster.pull (sub v hI J Z) x) a * f a := by
  have hm := marginal pad P K hI (discarded_inside v) x f hf
  simp only [Arrival.scalar,Transmit.retain,scalar_reduced v hI, mul_assoc,← mul_sum]
  exact congrArg (_ * ·) (hm.trans (sum_congr rfl fun a _ =>
    congrArg (· * f a) (reduced_sub s hp v hI pad P K hP hK x a)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
