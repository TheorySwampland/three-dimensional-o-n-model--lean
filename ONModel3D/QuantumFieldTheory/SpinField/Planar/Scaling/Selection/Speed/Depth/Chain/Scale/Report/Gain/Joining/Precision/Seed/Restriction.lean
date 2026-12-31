module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Inclusion

/-! Project a diagram onto the original token space when its
visits already cover its graph. The empty token on the discarded
part keeps every degree bound and is never read on valid inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Support (unit Carrier measurable_carrier)
open Acceleration.Start (entry grade)

def valid (Y : Finset Site) : Set (Fiber F u r X) :=
  {w | Y ⊆ X ∧ Carrier F u r Y w.val}

theorem measurable_valid (Y : Finset Site) :
    MeasurableSet (valid (F := F) (u := u) (r := r) (X := X) Y) :=
  (MeasurableSet.const _).inter (measurable_subtypeVal (measurable_carrier F u r Y))

def restrict (w : Mark F u r X) : Token F u r X :=
  if h : w.2 ∈ valid w.1 then ⟨(w.1,w.2.val),h⟩
  else entry (Finset.empty_subset X) (unit F u r ∅)

theorem measurable_restrict :
    Measurable (restrict (F := F) (u := u) (r := r) (X := X)) := by
  refine measurable_from_prod_countable_right fun Y => ?_
  let f : ↥(valid (F := F) (u := u) (r := r) (X := X) Y) → Token F u r X :=
    fun w => ⟨(Y,w.val.val),w.property⟩
  have hf : Measurable f :=
    (measurable_const.prodMk (measurable_subtypeVal.comp measurable_subtypeVal)).subtype_mk
  exact hf.dite (measurable_const (a := entry (Finset.empty_subset X) (unit F u r ∅)))
    (measurable_valid Y)

theorem mark_restrict (w : Mark F u r X) (h : w.2 ∈ valid w.1) : mark (restrict w) = w := by
  rw [restrict,dite_eq_left h]
  rfl

theorem restrict_card (w : Mark F u r X) : (tag (restrict w)).card ≤ w.1.card := by
  unfold restrict
  split
  · exact le_rfl
  · exact Nat.zero_le _

def reduce (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    N (Mark F u r X) →L[ℝ] N (Token F u r X) :=
  N.reindex restrict measurable_restrict

theorem reduce_mem {μ : N (Mark F u r X)} (hm : μ ∈ flag F u r X l) :
    reduce F u r X μ ∈ grade F u r X l := by
  intro f hf
  rw [reduce,N.eval_reindex]
  refine hm _ fun w hw => ?_
  rw [N.pre_apply]
  exact hf _ ((restrict_card _).trans hw)

theorem embed_reduce {μ : N (Mark F u r X)}
    (h : ∀ f : Table.Map (Mark F u r X), (∀ w, w.2 ∈ valid w.1 → f w = 0) →
      N.eval _ μ f = 0) : embed F u r X (reduce F u r X μ) = μ := by
  apply N.ext
  intro f
  rw [embed,N.eval_reindex,reduce,N.eval_reindex,← sub_eq_zero,← map_sub]
  apply h
  intro w hw
  change N.pre restrict measurable_restrict (N.pre mark measurable_mark f) w - f w = 0
  rw [N.pre_apply,N.pre_apply,mark_restrict w hw,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
