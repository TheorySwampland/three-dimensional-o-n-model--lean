module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Whole

/-! At the initial level, all selected sites are present with the
same child scale, including the distinguished site. Thus the released
reading agrees with the restriction of the complete product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Block

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (tile center zone vacuum)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n : ℕ} {u t : ℝ} {η : Wide}
    (b : Block F m u t) {hA : 1 ≤ F.protect}
    (Y : Fan F m M N n u) {L : Mass F u →L[ℝ] ℝ}

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

theorem index_zero (i : Fin n) : ∃ j, Y.index (Y.future 0) j = i := by
  have he : i ∈ Insert.insert Y.k (Y.future 0) := by
    by_cases h : i = Y.k
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr ((Y.mem_future _ _).mpr ⟨h,(Nat.zero_le M).trans_lt
      Y.b.terminal |>.ne,Nat.zero_le _⟩))
  exact ⟨(Insert.insert Y.k (Y.future 0)).equivFin ⟨i,he⟩,congrArg Subtype.val
    ((Insert.insert Y.k (Y.future 0)).equivFin.symm_apply_apply ⟨i,he⟩)⟩

def initial (η : Wide) (hA : 1 ≤ F.protect) (L : E →L[ℝ] ℝ) (X : Fin n → E) :=
  L ((Y.raw (Nat.zero_le M)).product η hA Y.small (X ∘ Y.index (Y.future 0)))

theorem initial_tested (hL : Initial.Tested L) :
    Array.Tested Initial.Tested (initial Y η hA L) := by
  obtain ⟨T,hT⟩ := hL
  intro X i
  obtain ⟨j,rfl⟩ := index_zero Y i
  unfold initial
  simp_rw [hT,Array.aligned (Y.index_injective (Y.future 0)) X j]
  exact Initial.product_tested _ _ _ _ _ _ _

theorem initial_insert (hL : Initial.Tested L) (hp : Fan.Permutes η L)
    {f : Fin n → I} (hf : Function.Injective f)
    (hx : ∀ i, Y.x i = Report.center (f i).val) :
    Array.Insert (b.test η hA L) (vacuum F u η) f (initial Y η hA L) := by
  refine b.insert hL hp hf (initial_tested Y hL) (fun x => ?_)
  let S := Y.raw (Nat.zero_le M)
  let e := Y.index (Y.future 0)
  refine ⟨S.assemble (x ∘ e),congrArg L (S.product_point η hA Y.small (x ∘ e)),?_⟩
  intro z
  change z ∈ nodes (Placement.stack _) ↔ _
  rw [stack_mem]
  have he (i) : S.scale i = tile F m 0 := by
    apply Subtype.ext
    rw [show S = Y.raw (Nat.zero_le M) from rfl,Y.raw_scale]
    simp
  have hc (i) : S.center i = Report.center (f (e i)).val :=
    (Y.stage_center (Nat.zero_le M) i).trans (hx _)
  have hz (i : Fin n) (w : Family) : nodes (Placement.place (Report.center (f i).val) (tile F m 0) w) =
      (nodes w).image (act (Report.center (f i).val,tile F m 0)) :=
    Initial.Place.nodes (Report.center (f i).val,tile F m 0) w
  change (∃ i, z ∈ nodes (Placement.place (S.center i) (S.scale i) (x (e i)).val)) ↔ _
  simp only [hc,he,hz]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := index_zero Y i
  exact ⟨j,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Block
end
