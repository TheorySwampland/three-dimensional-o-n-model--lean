module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Reveal

/-! The left readout, its retained rim, and the right exterior readout
are measurable in the corresponding actual plane observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Plane (Bit block layer)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Reveal (seen)

private theorem measurable_bit (s : Finset Bit) (i : ↥s) :
    Measurable[table s] (fun x : Config => Plane.word x i) := by
  rw [← observe_comap]
  exact (measurable_pi_apply i).comp (comap_measurable (observe s))

private theorem table_union (s t : Finset Bit) : table s ⊔ table t = table (s ∪ t) := by
  refine le_antisymm (sup_le (Plane.Bridge.Bits.mono Finset.subset_union_left)
    (Plane.Bridge.Bits.mono Finset.subset_union_right)) ?_
  rw [← observe_comap (s ∪ t)]
  apply Measurable.comap_le
  refine @Measurable.of_eval Config (↥(s ∪ t)) (fun _ => Bool) (table s ⊔ table t) _
    (observe (s ∪ t)) fun i => ?_
  rcases Finset.mem_union.mp i.property with hi | hi
  · exact (measurable_bit s ⟨i,hi⟩).mono le_sup_left le_rfl
  · exact (measurable_bit t ⟨i,hi⟩).mono le_sup_right le_rfl

private theorem comap_pair {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (f : α → β) (g : α → γ) :
    MeasurableSpace.comap (fun x => (f x,g x)) inferInstance =
      MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap g inferInstance :=
  MeasurableSpace.comap_prodMk f g

theorem rim_comap (A P : Finset Sweep.Site) (m : ℕ) :
    MeasurableSpace.comap (rim A P m) inferInstance = table (block m (P \ A)) := by
  rw [rim,observe_comap,Plane.block_sdiff]

theorem head_comap {A P : Finset Sweep.Site} (ha : A ⊆ P) (m : ℕ) :
    MeasurableSpace.comap (head A P m) inferInstance = table (block m P) := by
  unfold head
  rw [comap_pair (observe (block m A)) (rim A P m),observe_comap,rim_comap,table_union,
    Plane.block_sdiff,Finset.union_sdiff_of_subset (Plane.block_mono le_rfl ha)]

theorem tag_comap {I : Type} [MeasurableSpace I] (A P : Finset Sweep.Site) (m : ℕ)
    (a : Head A P m → I) :
    MeasurableSpace.comap (Label.tag a ∘ head A P m) inferInstance =
      MeasurableSpace.comap (a ∘ head A P m) inferInstance ⊔ table (block m (P \ A)) := by
  change MeasurableSpace.comap (fun x => ((a ∘ head A P m) x,rim A P m x)) inferInstance = _
  rw [comap_pair (a ∘ head A P m) (rim A P m),rim_comap]

theorem seen_eq_information (A : Set Sweep.Site) :
    seen A = Recovery.Cell.information (Plane.place '' A) :=
  (Recovery.Cell.information_eq _).symm

theorem table_le_seen (A : Finset Sweep.Site) (m : ℕ) : table (block m A) ≤ seen A :=
  (le_iSup (fun k => table (block k A)) m).trans_eq (Reveal.digits_sup A)

theorem measurable_head_seen {A P : Finset Sweep.Site} (ha : A ⊆ P) (m : ℕ) :
    Measurable[seen P] (head A P m) :=
  (comap_measurable (head A P m)).mono ((head_comap ha m).trans_le (table_le_seen P m)) le_rfl

theorem measurable_rim_seen (A P : Finset Sweep.Site) (m : ℕ) :
    Measurable[seen ↑(P \ A)] (rim A P m) :=
  (comap_measurable (rim A P m)).mono ((rim_comap A P m).trans_le (table_le_seen (P \ A) m)) le_rfl

theorem measurable_rest_seen {B P Q : Finset Sweep.Site} {n : ℕ} (m : ℕ)
    (hq : Q ⊆ layer n) (hd : Disjoint P Q) (hb : B ⊆ Q) :
    Measurable[seen ↑(layer n \ P)] (rest B P Q n m) := by
  have hQ : Q ⊆ layer n \ P := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hq hx,fun hp => Finset.disjoint_left.mp hd hp hx⟩
  have hZ : layer n \ (P ∪ Q) ⊆ layer n \ P := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hp)⟩
  let s := block m (layer n) \ (block m P ∪ block m Q)
  have hs : s ⊆ block m (layer n \ P) := by
    simpa only [s,Plane.block_sdiff,Plane.block_union] using Plane.block_mono le_rfl hZ
  have hhead := (measurable_head_seen hb m).mono (Reveal.seen_mono (Finset.coe_subset.mpr hQ)) le_rfl
  have hobs : Measurable[seen ↑(layer n \ P)] (observe s) :=
    (comap_measurable (observe s)).mono ((observe_comap s).trans_le
      ((Plane.Bridge.Bits.mono hs).trans (table_le_seen (layer n \ P) m))) le_rfl
  exact hhead.prodMk hobs

theorem table_empty : table (∅ : Finset Bit) = ⊥ := by
  rw [← observe_comap]
  have h : observe ∅ = fun _ => observe ∅ PhaseDiagram.XY.aligned := by
    funext x i
    exact (Finset.notMem_empty i.val i.property).elim
  rw [h,MeasurableSpace.comap_const]

theorem rim_label_comap {I : Type*} [MeasurableSpace I] (A P : Finset Sweep.Site) (m : ℕ)
    (a : Rim A P m → I) :
    MeasurableSpace.comap (a ∘ rim A P m) inferInstance =
      MeasurableSpace.comap (a ∘ rim A P m) inferInstance ⊔ table (block m ∅) := by
  rw [Plane.block_empty,table_empty,sup_bot_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
