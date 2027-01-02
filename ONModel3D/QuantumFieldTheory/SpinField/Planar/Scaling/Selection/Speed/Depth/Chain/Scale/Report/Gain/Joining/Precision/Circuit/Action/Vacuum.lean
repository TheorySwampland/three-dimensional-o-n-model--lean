module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Patch

/-! Sum all letters omitted by the roster before applying the contraction, without changing the price of any visible slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Roster (Words pull)
open Letter.Period.Magnetic.Report (vacuum)
variable {C : Type} {E : Finset Site} {i : Site}
    {S : Finset Port}
    (z : Input F u v r B) (W : C → Slot.Mass F u)

theorem patch_other (hi : i ∉ E) (a : C) (x : Words C E) :
    changeLetter (patch z W E x) i (W a) =
      patch (changeLetter z i (W a)) W E x := by
  funext j
  cases j with
  | old => simp only [patch,change_away _ (by simp : Port.old ≠ Port.letter i)]
  | group X => simp only [patch,change_away _ (by simp : Port.group X ≠ Port.letter i)]
  | letter y =>
    by_cases hy : y = i
    · subst y
      simp only [patch,hi,dite_false,change_here]
      rfl
    have he : Port.letter y ≠ Port.letter i := fun h => hy (Port.letter.inj h)
    simp only [patch,change_away _ he]
    rfl

variable [Fintype C] {f : Input F u v r B → Space F w s X}
    {T : Space F w s X →L[ℝ] ℝ}

theorem sum_slot (hf : Uses S f) (ht : Tested T) (hi : Port.letter i ∈ S) :
    ∑ c, T (f (changeLetter z i (W c))) =
      T (f (changeLetter z i (∑ c, W c))) := by
  obtain ⟨q,hq⟩ := hf.test z (.letter i) hi T ht
  let L : Slot.Mass F u →L[ℝ] ℝ := (N.eval (Slot.Local F u)).flip q
  have he (a : Slot.Mass F u) : T (f (changeLetter z i a)) = L a := hq a
  simp only [he,map_sum]

theorem refund (hf : Uses S f) (ht : Tested T) (he : E.image Port.letter ⊆ S)
    (hw : ∑ c, W c = vacuum F u η) :
    ∑ x : Words C E, T (f (patch z W E x)) =
      T (f (silenced η (E.image Port.letter) z)) := by
  induction E using Finset.induction_on generalizing z with
  | empty =>
    let _ : Unique (Words C ∅) := ⟨⟨fun i => (notMem_empty _ i.property).elim⟩,
      fun _ => funext fun i => (notMem_empty _ i.property).elim⟩
    rw [Fintype.sum_unique,patch_empty,image_empty,clear_empty]
  | @insert i E hi ih =>
    have he' : E.image Port.letter ⊆ S :=
      (image_mono _ (subset_insert i E)).trans he
    have ho : Port.letter i ∉ E.image Port.letter := by simpa using hi
    rw [← (peel hi C).symm.sum_comp,Fintype.sum_prod_type]
    simp only [patch_insert,patch_other _ _ hi,ih _ he',change_off _ _ ho]
    rw [sum_slot _ W hf ht (he (mem_image_of_mem _ (mem_insert_self i E))),hw]
    exact congrArg (fun y => T (f y)) (silenced_insert η z E i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
