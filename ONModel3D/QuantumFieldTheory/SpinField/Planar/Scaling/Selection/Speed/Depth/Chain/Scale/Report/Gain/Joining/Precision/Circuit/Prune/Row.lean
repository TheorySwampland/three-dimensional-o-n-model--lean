module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Kernel

/-! Marginal mass of an unchanged parent is one, while an unread difference row contributes zero. -/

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

def row (x : Words C X) (D : Finset Site) (a : Words C A) :=
  Regroup.active (Roster.pay pad P a x) (Roster.pay pad L₀ a x) A D

theorem row_kernel (x : Words C X) (D : Finset Site) (a : Words C A) :
    row pad P K x D a =
      Raise.kernel (Raise.marked A D) (Roster.lawsAt pad P x) (Roster.lawsAt pad L₀ x) a := by
  unfold row Roster.pay
  rw [Regroup.activated (fun y => P y (Roster.word pad x m y))
    (fun y => K (Roster.word pad x m y)) (Roster.get pad a)]
  exact congrArg (Raise.kernel _ _ _) (funext fun i => Roster.get_mem pad a i.property)

theorem row_sum (x : Words C X) (D : Finset Site) (A : Finset Site) :
    ∑ a : Words C A, row pad P K x D a = if Disjoint A D then 1 else 0 := by
  simp only [row_kernel]
  by_cases h : Disjoint A D
  · have he : Raise.marked A D = ∅ := by
      refine eq_empty_of_forall_notMem fun i hi => ?_
      exact disjoint_left.mp h i.property (mem_filter.mp hi).2
    rw [ite_eq_left h,he]
    exact Arrival.ordinary (I := ↥A) inferInstance (Roster.lawsAt pad P x)
      (Roster.lawsAt pad L₀ x)
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  rw [ite_eq_right h]
  exact Arrival.zero (I := ↥A) inferInstance (Raise.marked A D) (Roster.lawsAt pad P x)
    (Roster.lawsAt pad L₀ x) ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_attach _ _,hj⟩⟩

theorem row_sub (x : Words C X) (D : Finset Site) (a : Words C A) (h : I ⊆ A) :
    Regroup.active (Roster.pay pad P a x) (Roster.pay pad L₀ a x) I D =
      row pad P K x D (Roster.pull h a) := by
  refine prod_congr rfl fun y hy => ?_
  simp only [Roster.pay,Roster.get_mem pad a (h hy),
    Roster.get_mem pad (Roster.pull h a) hy]
  rfl

theorem row_split (x : Words C X) (D : Finset Site) (a : Words C A) (h : I ⊆ A) :
    row pad P K x D a =
      row pad P K x D (Roster.pull (sdiff_subset : A \ I ⊆ A) a) *
      row pad P K x D (Roster.pull h a) := by
  rw [← row_sub,← row_sub,row,Regroup.active,← prod_sdiff h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
