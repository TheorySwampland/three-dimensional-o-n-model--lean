module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sensed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Separate

/-! Factor a product of tests on disjoint parts of the same random block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

namespace History

def embed (h : T ⊆ S) : ↥T ↪ ↥S :=
  ⟨fun x => ⟨x.val,h x.property⟩,fun _ _ e => Subtype.ext (congrArg (fun z : ↥S => z.val) e)⟩

theorem support_mono (K : Channel (width m) A) (h : T ⊆ S) : K.support T ⊆ K.support S := by
  intro z hz
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨i,h hi,hi'⟩

theorem support_union (K : Channel (width m) A) (T : I → Finset Site)
    (h : ∀ i, K.support (T i) ⊆ S) : K.support (univ.biUnion T) ⊆ S := by
  intro z hz
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hz
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact h j (mem_biUnion.mpr ⟨i,hj,hi'⟩)

theorem disjoint_up (h : K.cell.Nonempty) (hd : Disjoint (K.support S) (K.support T)) :
    Disjoint S T := by
  obtain ⟨j,hj⟩ := h
  exact disjoint_left.mpr fun i hi hi' => disjoint_left.mp hd
    (K.address (⟨i,hi⟩ : ↥S) ⟨j,hj⟩).property (K.address (⟨i,hi'⟩ : ↥T) ⟨j,hj⟩).property

variable [Nonempty A]

omit [Fintype I] in
theorem factor (K : Channel (width m) A) (x : ↥(K.support S) → A)
    (T : I → Finset Site) (h : ∀ i, T i ⊆ S) (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (f : ∀ i, (↥(T i) → A) → ℝ) (s : Finset I) :
    (K.block S x).mean (fun z => ∏ i ∈ s, f i (project (h i) z)) =
      ∏ i ∈ s, (K.block (T i) (project (support_mono K (h i)) x)).mean (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    have hs : ∀ z w : ↥S → A, (∀ j ∉ Set.range (embed (h i)), z j = w j) →
        ∏ j ∈ s, f j (project (h j) z) = ∏ j ∈ s, f j (project (h j) w) := by
      intro z w hzw
      refine prod_congr rfl fun j hj => congrArg (f j) ?_
      funext u
      apply hzw (embed (h j) u)
      rintro ⟨a,ha⟩
      have hne : i ≠ j := by rintro rfl; exact hi hj
      have hu : a.val = u.val := congrArg Subtype.val ha
      exact disjoint_left.mp (hd hne) (hu ▸ a.property) u.property
    rw [← ih,mul_comm ((K.block (T i) _).mean _)]
    simp_rw [mul_comm (f i _)]
    exact Letter.Packet.Field.Overlap.factor (fun i : ↥S => K.rule (x ∘ K.address i))
      (embed (h i)) _ (f i) hs

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
