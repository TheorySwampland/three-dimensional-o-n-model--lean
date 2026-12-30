module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Scale
import Mathlib.Data.Finset.Sort

/-! Operations on finite families: joining two families, changing every item
and keeping the items with a given property. All are Borel maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point)
open Critical (Spacing)

variable {Y Q E : Type*} [MeasurableSpace Y] [MeasurableSpace Q] [MeasurableSpace E]

/-- An item which is used where a family has no entry. -/
def blank : Item := .inl (0,⟨1,one_pos⟩,0)

open scoped Classical in
/-- The entries of a family which has the given number of items. -/
def slots (n : ℕ) (w : Family) : Fin n → Item := if h : w.1 = n then h ▸ w.2 else fun _ => blank

theorem slots_eq (w : Family) : (⟨w.1,slots w.1 w⟩ : Family) = w := by
  rw [slots,dite_eq_left rfl]

theorem measurable_slots (n : ℕ) : Measurable (slots n) := by
  refine measurable_family fun m => ?_
  by_cases h : m = n
  · subst h
    have : (fun x : Fin m → Item => slots m ⟨m,x⟩) = id := by
      funext x
      rw [slots,dite_eq_left rfl]
      rfl
    rw [this]
    exact measurable_id
  · have : (fun x : Fin m → Item => slots n ⟨m,x⟩) = fun _ _ => blank := by
      funext x
      rw [slots,dite_eq_right h]
    rw [this]
    exact measurable_const

theorem measurable_length : Measurable fun w : Family => w.1 :=
  measurable_family fun _ => measurable_const

/-- Measurability of a function of a family and a parameter is tested for
each number of items. -/
theorem measurable_family_prod {f : Family × Q → E}
    (h : ∀ n, Measurable fun q : (Fin n → Item) × Q => f (⟨n,q.1⟩,q.2)) : Measurable f := by
  let F (q : ℕ × (Family × Q)) : E := f (⟨q.1,slots q.1 q.2.1⟩,q.2.2)
  have hF : Measurable F := measurable_from_prod_countable_right fun n =>
    (h n).comp (((measurable_slots n).comp measurable_fst).prodMk measurable_snd)
  have he : f = F ∘ fun q : Family × Q => (q.1.1,q) := by
    funext q
    change f q = f (⟨q.1.1,slots q.1.1 q.1⟩,q.2)
    rw [slots_eq]
  rw [he]
  exact hF.comp ((measurable_length.comp measurable_fst).prodMk measurable_id)

/-- Put two families together. -/
def join (v w : Family) : Family := ⟨v.1+w.1,Fin.append v.2 w.2⟩

theorem measurable_join : Measurable fun q : Family × Family => join q.1 q.2 := by
  refine measurable_family_prod fun n => ?_
  have h : Measurable fun q : Family × (Fin n → Item) => join ⟨n,q.2⟩ q.1 := by
    refine measurable_family_prod fun m => ?_
    refine (measurable_mk (n+m)).comp (measurable_pi_iff.mpr fun i => ?_)
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (measurable_pi_apply i).comp measurable_snd
    | right i =>
      simp only [Fin.append_right]
      exact (measurable_pi_apply i).comp measurable_fst
  exact h.comp (measurable_snd.prodMk measurable_fst)

/-- Change every item of a family. -/
def each (f : Y → Item → Item) (y : Y) (w : Family) : Family := ⟨w.1,fun i => f y (w.2 i)⟩

theorem measurable_each {f : Y → Item → Item} (hf : Measurable fun q : Y × Item => f q.1 q.2) :
    Measurable fun q : Family × Y => each f q.2 q.1 := by
  refine measurable_family_prod fun n => (measurable_mk n).comp (measurable_pi_iff.mpr fun i => ?_)
  exact hf.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

open scoped Classical in
/-- Keep the items with a given property. -/
def sift (S : Set (Y × Item)) (y : Y) (w : Family) : Family :=
  let s := Finset.univ.filter fun i => (y,w.2 i) ∈ S
  ⟨s.card,w.2 ∘ s.orderEmbOfFin rfl⟩

theorem measurable_sift {S : Set (Y × Item)} (hS : MeasurableSet S) :
    Measurable fun q : Family × Y => sift S q.2 q.1 := by
  classical
  refine measurable_family_prod fun n => ?_
  let _ : MeasurableSpace (Finset (Fin n)) := ⊤
  have : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => trivial⟩
  let g (q : (Fin n → Item) × Y) : Finset (Fin n) := Finset.univ.filter fun i => (q.2,q.1 i) ∈ S
  have hg : Measurable g := by
    refine measurable_to_countable' fun s => ?_
    have he : g ⁻¹' {s} = ⋂ i, {q | (q.2,q.1 i) ∈ S ↔ i ∈ s} := by
      ext q
      simp only [mem_preimage,mem_singleton_iff,mem_iInter,mem_ofPred_eq,Finset.ext_iff]
      refine forall_congr' fun i => ?_
      change (i ∈ Finset.univ.filter _ ↔ _) ↔ _
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ,true_and]
    rw [he]
    refine .iInter fun i => ?_
    have hi : MeasurableSet {q : (Fin n → Item) × Y | (q.2,q.1 i) ∈ S} :=
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)) hS
    by_cases h : i ∈ s
    · simpa only [h,iff_true] using hi
    · have he : {q : (Fin n → Item) × Y | (q.2,q.1 i) ∈ S ↔ i ∈ s} =
          {q : (Fin n → Item) × Y | (q.2,q.1 i) ∈ S}ᶜ := by
        ext q
        exact iff_false_right h
      rw [he]
      exact hi.compl
  have hF : Measurable fun q : Finset (Fin n) × ((Fin n → Item) × Y) =>
      (⟨q.1.card,q.2.1 ∘ q.1.orderEmbOfFin rfl⟩ : Family) := by
    refine measurable_from_prod_countable_right fun s => ?_
    exact (measurable_mk s.card).comp (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (s.orderEmbOfFin rfl i)).comp measurable_fst)
  exact hF.comp (hg.prodMk measurable_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
