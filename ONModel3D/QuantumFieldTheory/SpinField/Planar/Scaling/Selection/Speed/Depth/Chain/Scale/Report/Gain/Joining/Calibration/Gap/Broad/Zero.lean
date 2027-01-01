module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Whole

/-! In the uncompressed array the root alone has a different
input radius. The same admissibility test applies to the sparse layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (tile center zone vacuum)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n : ℕ} {u t : ℝ} {η : Wide}
    {v : ℝ} (p : Buffer F m u v t) {hA : 1 ≤ F.protect}
    (Y : Fan F m M N n u) (hm : 1 ≤ M) {L : Mass F u →L[ℝ] ℝ}

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

open Physical.Block (index_zero)

def initial (η : Wide) (hA : 1 ≤ F.protect) (L : E →L[ℝ] ℝ) (X : Fin n → E) :=
  L ((p.w.raw Y hm).product η hA Y.small (X ∘ Y.index (Y.future 0)))

theorem initial_tested (hL : Initial.Tested L) :
    Array.Tested Initial.Tested (p.initial Y hm η hA L) := by
  obtain ⟨T,hT⟩ := hL
  intro X i
  obtain ⟨j,rfl⟩ := index_zero Y i
  unfold initial
  simp_rw [hT,Array.aligned (Y.index_injective (Y.future 0)) X j]
  exact (p.w.raw Y hm).tested η hA Y.small _ _ T

theorem initial_insert (hL : Initial.Tested L) (hp : Fan.Permutes η L)
    {f : Fin n → I} (hf : Function.Injective f)
    (hx : ∀ i, Y.x i = Report.center (f i).val) :
    Array.Insert (p.test (f Y.k).val η hA L) (vacuum F u η) f (p.initial Y hm η hA L) := by
  refine p.insert _ hL hp hf (p.initial_tested Y hm hL) (fun x => ?_)
  let S := p.w.raw Y hm
  let e := Y.index (Y.future 0)
  let a := (f Y.k).val
  have h₁ (i : Fin n) : (f i).val = a ↔ i = Y.k :=
    ⟨fun h => hf (Subtype.ext h),fun h => h ▸ rfl⟩
  have hr (i) : S.room i = room (v := v) (u := u) a (f (e i)).val := by
    change (if e i = Y.k then v else u) = _
    simp only [room,h₁]
  have hs : S.allowed (x ∘ f ∘ e) ↔ allowed (v := v) a x := by
    refine ⟨fun h i => ?_,fun h j => ?_⟩
    · by_cases hi : i.val = a
      · have h' : i = f Y.k := Subtype.ext hi
        subst i
        have hb := h (Y.slot (Y.future 0))
        rw [hr,comp_apply,comp_apply,show e _ = Y.k from Y.index_slot _] at hb
        exact hb
      rw [room,ite_eq_right hi]
      exact (x i).property
    rw [hr]
    exact h _
  refine ⟨S.assemble (x ∘ f ∘ e),?_,?_⟩
  · change L (S.product η hA Y.small (fun i => point η ((x ∘ f ∘ e) i))) = _
    rw [S.product_point,hs]
  intro ha z
  rw [S.assembled _ (hs.mpr ha),stack_mem]
  have he (i) : S.scale i = size (F := F) a (f (e i)).val := by
    apply Subtype.ext
    rw [show S = p.w.raw Y hm from rfl,p.w.raw_scale,size]
    simp only [h₁]; rfl
  have hc (i) : S.center i = Report.center (f (e i)).val :=
    (p.w.stage_center Y hm i).trans (hx _)
  have hz (i : Fin n) (w : Family) : nodes (Placement.place (Report.center (f i).val)
      (size (F := F) a (f i).val) w) =
      (nodes w).image (act (Report.center (f i).val,size (F := F) a (f i).val)) :=
    Initial.Place.nodes (Report.center (f i).val,size (F := F) a (f i).val) w
  change (∃ i, z ∈ nodes (Placement.place (S.center i) (S.scale i) (x (f (e i))).val)) ↔ _
  simp only [hc,he,hz]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := index_zero Y i
  exact ⟨j,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer
end
