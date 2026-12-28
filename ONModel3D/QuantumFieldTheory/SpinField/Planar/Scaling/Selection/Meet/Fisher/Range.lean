module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Array

/-! A translation-invariant overlap bound for the private likelihood.
The controlling difference set is independent of both finite boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open UniqueCFT.Report Reading Reference Erase Finset
open scoped Classical

variable (U : Finset Site) {V : Finset Site}

def offsets := insert (0 : Site) ((U ×ˢ U).image fun z => z.1 - z.2)

def Near (i j : ↥V) : Prop := j.val - i.val ∈ offsets U

theorem offsets_pos : 0 < ((offsets U).card:ℝ) := by
  exact_mod_cast card_pos.mpr (show (offsets U).Nonempty from ⟨0,mem_insert_self _ _⟩)

theorem near_self (i : ↥V) : Near U i i := by simp [Near,offsets]

theorem near_symm (i j : ↥V) (h : Near U i j) : Near U j i := by
  unfold Near offsets at *
  rcases mem_insert.mp h with h|h
  · exact mem_insert.mpr (Or.inl (sub_eq_zero.mpr (sub_eq_zero.mp h).symm))
  obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,?_⟩))
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg he).trans (neg_sub _ _))

theorem near_card (J : Finset (↥V)) (i : ↥V) :
    ((J.filter (Near U i)).card:ℝ) ≤ (offsets U).card := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun j : ↥V => j.val-i.val)
    (fun _ hj => (mem_filter.mp hj).2) ?_
  exact fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h)

theorem near_of_read {i j : ↥V} (m : Site)
    (hi : ∃ k ∈ U, m + k = i.val) (hj : ∃ k ∈ U, m + k = j.val) :
    Near U i j := by
  obtain ⟨k,hk,he⟩ := hi
  obtain ⟨l,hl,hf⟩ := hj
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨(l,k),mem_product.mpr ⟨hl,hk⟩,by
    rw [← he,← hf,add_sub_add_left_eq_sub]⟩))

variable {U} {A : Type} [Fintype A] (a d : A)
    {b : ℕ} {K : Channel b A} {S : Finset Site} (h : K.support S ⊆ V)

theorem unchanged {i : ↥V} (m : ↥S)
    (hi : ¬ ∃ k ∈ K.cell, b • m.val + k = i.val) (x : ↥V → A) :
    project h (toggle a d i x) ∘ K.address m = project h x ∘ K.address m := by
  funext k
  exact away a d (show (⟨(K.address m k).val,h (K.address m k).property⟩ : ↥V) ≠ i from
    fun he => hi ⟨k,k.property,congrArg (fun z : ↥V => z.val) he⟩) x

theorem kernel_separate (hU : K.cell ⊆ U) {i j : ↥V} (hij : ¬ Near U i j) (y : ↥S → A) :
    Separate (toggle a d i) (toggle a d j) (fun x => (Taylor.kernel h x).mass y) := by
  apply Separate.prod (u := fun (m : ↥S) (x : ↥V → A) => (K.rule (project h x ∘ K.address m)).mass (y m))
  intro m
  apply Separate.of_constant _ _ (commute a d i j)
  by_cases hi : ∃ k ∈ K.cell, b • m.val + k = i.val
  · have hj : ¬ ∃ k ∈ K.cell, b • m.val + k = j.val := by
      obtain ⟨k,hk,he⟩ := hi
      rintro ⟨l,hl,hf⟩
      exact hij (near_of_read U _ ⟨k,hU hk,he⟩ ⟨l,hU hl,hf⟩)
    exact Or.inr fun x => by rw [unchanged a d h m hj x]
  exact Or.inl fun x => by rw [unchanged a d h m hi x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
