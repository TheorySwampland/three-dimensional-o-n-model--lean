module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law

/-! Represent a local observation of a long word by the law of its restriction. Both alternatives use the same rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Reference MeasureTheory
open Meet.Reading (project fiber)
open scoped Classical

abbrev Pattern (A : Type) (S : Finset Site) := ↥S → A

variable {A Y : Type} {S T : Finset Site}

/-- A view is local on T if letters off T have no influence. -/
def Local (T : Finset Site) (F : Pattern A S → Y) : Prop :=
  ∀ x y, (∀ i : ↥S, i.val ∈ T → x i = y i) → F x = F y

def fill [Nonempty A] (x : Pattern A S) (i : Site) : A :=
  if h : i ∈ S then x ⟨i,h⟩ else Classical.choice inferInstance

theorem fill_apply [Nonempty A] (x : Pattern A S) {i : Site} (hi : i ∈ S) :
    fill x i = x ⟨i,hi⟩ := dite_eq_left hi

theorem Local.factor [Nonempty A] {F : Pattern A S → Y} (h : Local T F) (hT : T ⊆ S) :
    ∃ g : Pattern A T → Y, F = g ∘ project hT := by
  refine ⟨fun x => F (fun j => fill x j.val),?_⟩
  funext x
  refine h x _ (fun i hi => ?_)
  exact (fill_apply (project hT x) hi).symm

variable [Fintype A] [MeasurableSpace A]

abbrev data (p q : Letters A) (S : Finset Site) : Pair where
  Ω := Pattern A S
  atoms := univ
  p := entries p S
  q := entries q S
  left _ _ := measureReal_nonneg
  right _ _ := measureReal_nonneg

variable [MeasurableSingletonClass A]

theorem entries_project (p : Letters A) (hT : T ⊆ S) (g : Pattern A T → ℝ) :
    (∑ x, entries p S x * g (project hT x)) = ∑ y, entries p T y * g y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := project hT) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  have he (x : Pattern A S) (hx : x ∈ univ.filter (fun x => project hT x = y)) :
      entries p S x * g (project hT x) = entries p S x * g y := by
    rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl he,← sum_mul]
  exact congrArg (· * g y) (fiber p.toMeasure hT y)

theorem attained_id {X : Type} [Fintype X] (x : X) : x ∈ (univ : Finset X).image id :=
  mem_image_of_mem id (mem_univ x)

theorem project_data (p q : Letters A) (hT : T ⊆ S) :
    Realizes (data p q S) (data p q T) (project hT) id where
  maps _ _ := attained_id _
  left := entries_project p hT
  right := entries_project q hT

theorem local_data [Nonempty A] (p q : Letters A) {F : Pattern A S → Y}
    (h : Local T F) (hT : T ⊆ S) :
    Readable (data p q T) (view (data p q S) F) := by
  obtain ⟨g,rfl⟩ := h.factor hT
  have hr : Realizes (data p q T) (data p q S) g (g ∘ project hT) := by
    refine ⟨fun y _ => ?_,fun φ => (entries_project p hT (φ ∘ g)).symm,
      fun φ => (entries_project q hT (φ ∘ g)).symm⟩
    let x : Pattern A S := fun i => fill y i.val
    have he : project hT x = y := funext fun j => fill_apply y j.property
    exact mem_image.mpr ⟨x,mem_univ _,congrArg g he⟩
  exact hr.observes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
