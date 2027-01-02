module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Batch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Kernel

/-! The signed coefficient on the retained parent word uses a difference row only at an extra selected marker. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained)
open Raise (Touched Record)
open Network Network.Flow
open Parent (Entries)
open Support (Space)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target retain Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} [Fintype C] {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X : Finset Site} {p : Marked}
    (v : ↥(options m (A \ M) p)) (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "L₀" => (fun _ : Site => K)
local notation "D₀" => discarded m p v.val
local notation "E₀" => Raise.marked (target m M p) (discarded m p v.val)
set_option maxHeartbeats 1100000

theorem same_range {I : Type} (j k : Fintype I) : @Finset.univ I j = @Finset.univ I k :=
  congrArg (fun a => @Finset.univ I a) (Subsingleton.elim j k)

theorem cost {I : Type} [Fintype I] (j : Fintype (I → C)) {t : ℝ}
    (N : Finset I) (f g : I → Law C)
    (he : ∀ i ∈ N, ∑ a, |(f i).mass a - (g i).mass a| ≤ t) :
    ∑ a ∈ @Finset.univ (I → C) j, |Raise.kernel N f g a| ≤ t^N.card := by
  refine le_trans ?_ (Raise.kernel_cost N f g he)
  exact le_of_eq (sum_congr (same_range _ _) (fun _ _ => rfl))

theorem zero {I : Type} [Fintype I] (j : Fintype (I → C))
    (N : Finset I) (f g : I → Law C) (he : N.Nonempty) :
    ∑ a ∈ @Finset.univ (I → C) j, Raise.kernel N f g a = 0 := by
  refine Eq.trans ?_ (Raise.kernel_zero N f g he)
  exact sum_congr (same_range _ _) (fun _ _ => rfl)

theorem total {I : Type} [Fintype I] (f g : I → Law C) :
    ∑ a, Raise.kernel ∅ f g a = 1 := by
  rw [Raise.kernel_empty]
  exact Law.total (Law.array f)

theorem ordinary {I : Type} [Fintype I] (j : Fintype (I → C)) (f g : I → Law C) :
    ∑ a ∈ @Finset.univ (I → C) j, Raise.kernel ∅ f g a = 1 := by
  refine Eq.trans ?_ (total f g)
  exact sum_congr (same_range _ _) (fun _ _ => rfl)

theorem as_kernel (x : Words C R₀) (a : Words C M₀) :
    retain v pad P L₀ J x a =
      Raise.kernel E₀ (Roster.lawsAt pad P x) (Roster.lawsAt pad L₀ x) a := by
  unfold retain Roster.pay
  rw [Regroup.activated (fun y => P y (Roster.word pad x m y))
    (fun y => K (Roster.word pad x m y)) (Roster.get pad a)]
  exact congrArg (Raise.kernel _ _ _) (funext fun i => Roster.get_mem pad a i.property)

theorem discard_count : (E₀).card = (p.1 \ v.val).card := by
  have hv := mem_options.mp v.property
  exact (Raise.marked_card (hv.inside.trans (subset_union_right : Draw.output m p.2 ⊆ M₀))).trans
    ((Raise.marked_card hv.inside).symm.trans hv.card)

theorem adjusted {t : ℝ}
    (ht : ∀ y ∈ A, ∀ w, ∑ a, |(P y w).mass a - (K w).mass a| ≤ t)
    (x : Words C R₀) :
    ∑ a, |retain v pad P L₀ J x a| ≤ t^(p.1 \ v.val).card := by
  simp only [as_kernel]
  rw [← discard_count v]
  refine cost (I := ↥(M₀)) inferInstance E₀ (Roster.lawsAt pad P x)
    (Roster.lawsAt pad L₀ x) (t := t) ?_
  intro i hi
  have he : i.val ∈ D₀ := (mem_filter.mp hi).2
  have hm := (Lift.marked_only (mem_options.mp v.property).2.1).1 he
  exact ht i.val (mem_sdiff.mp hm).1 _

theorem discard_zero (hv : v.val ≠ p.1) (x : Words C R₀) :
    ∑ a, retain v pad P L₀ J x a = 0 := by
  simp only [as_kernel]
  refine zero (I := ↥(M₀)) inferInstance E₀ (Roster.lawsAt pad P x)
    (Roster.lawsAt pad L₀ x) ?_
  rw [← card_pos,discard_count,card_sdiff_of_subset (mem_options.mp v.property).1]
  exact Nat.sub_pos_of_lt (card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_options.mp v.property).1,hv⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
