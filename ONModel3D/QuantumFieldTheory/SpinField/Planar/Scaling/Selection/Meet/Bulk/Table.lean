module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Root

/-! On a finite observation window the local gradient condition is
automatic for any sum of translates away from its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open UniqueCFT.Report Reference Fisher Finset
open scoped Classical

variable {A : Type} {U T V D : Finset Site} {J : Finset (↥V)}
    (a d : A) (f : (↥U → A) → ℝ)

def Covers (U T V : Finset Site) : Prop := ∀ z ∈ T, ∀ u ∈ U, z+u ∈ V

def Inside (U T : Finset Site) (J : Finset (↥V)) : Prop :=
  ∀ i ∈ J, ∀ u ∈ U, i.val-u ∈ T

variable (h : Covers U T V)

def table (x : ↥V → A) :=
  ∑ z : ↥T, f fun u => x ⟨z.val+u.val,h _ z.property _ u.property⟩

theorem restrict_table (x : Site → A) : table f h (V.restrict x) = sumOn f T x := by
  unfold sumOn
  rw [← sum_attach T,attach_eq_univ]
  rfl

theorem restrict_toggle (i : ↥V) (x : Site → A) :
    toggle a d i (V.restrict x) = V.restrict (toggle a d i.val x) := by
  funext j
  change _ = toggle a d i.val x j.val
  by_cases he : j = i
  · subst j
    rw [at_site,at_site]
    rfl
  rw [away a d he,away a d (Subtype.val_injective.ne he)]
  rfl

theorem table_change (hi : Inside U T J) (i : ↥V) (him : i ∈ J) (x : Site → A) :
    change (toggle a d i) (table f h) (V.restrict x) = root a d f (shift i.val x) := by
  rw [change,restrict_toggle,restrict_table,restrict_table]
  exact root_eq a d f i.val (hi i him) x

theorem offsets_mono (hU : U ⊆ D) : offsets U ⊆ offsets D :=
  insert_subset_insert _ (image_mono _ (product_subset_product hU hU))

theorem local_table (hU : U ⊆ D) (hi : Inside U T J) :
    Fisher.Local a d D J (table f h) := by
  intro i him j hjm hij x
  let y := fun k : Site => if hk : k ∈ V then x ⟨k,hk⟩ else a
  have hxy : V.restrict y = x := funext fun k => dite_eq_left k.property
  rw [← hxy,restrict_toggle,table_change a d f h hi j hjm,table_change a d f h hi j hjm]
  apply root_reads
  intro u hu
  refine away a d (show j.val+u ≠ i.val from ?_) y
  intro he
  apply hij
  apply near_symm
  unfold Near
  rw [← he,add_sub_cancel_left]
  exact offsets_mono hU hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
