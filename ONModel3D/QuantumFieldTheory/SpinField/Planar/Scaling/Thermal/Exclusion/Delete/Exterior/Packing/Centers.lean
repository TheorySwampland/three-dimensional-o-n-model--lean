module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Table

/-! Measurability of a moving finite set of centers. The elimination
rules track radii, products, and tests for all current centers, including
the case where the list presents the same point twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Finset E} {x y : Ω → E}

structure Centers (S : Ω → Finset E) : Prop where
  all : ∀ P : Ω → E → Prop, (∀ x : Ω → E, Measurable x → MeasurableSet {i | P i (x i)}) →
    MeasurableSet {i | ∀ z ∈ S i, P i z}
  rad : ∀ x : Ω → E, Measurable x → Measurable (fun i => radius (S i) (x i))
  product : ∀ g : Ω → E → ℝ, (∀ x : Ω → E, Measurable x → Measurable (fun i => g i (x i))) →
    Measurable (fun i => ∏ z ∈ S i, g i z)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Centers.empty : Centers (fun _ : Ω => (∅ : Finset E)) := by
  refine ⟨fun P _ => ?_,fun x _ => ?_,fun g _ => ?_⟩
  · simp
  · have hz (z : E) : radius ∅ z = 1 := by
      rw [radius,Finset.erase_empty]
      exact (gap_cases ∅ z).resolve_right (by simp)
    simp only [hz,measurable_const]
  simp

theorem Centers.member (h : Centers S) (hx : Measurable x) :
    MeasurableSet {i | x i ∈ S i} := by
  have ht := h.all (fun i z => x i ≠ z) (fun z hz => (measurableSet_eq_fun hx hz).compl)
  convert ht.compl using 1
  ext i
  simp

theorem Centers.adjoin (h : Centers S) (hy : Measurable y) :
    Centers (fun i => insert (y i) (S i)) := by
  refine ⟨fun P hP => ?_,fun x hx => ?_,fun g hg => ?_⟩
  · simp only [Finset.forall_mem_insert]
    exact (hP y hy).inter (h.all P hP)
  · have hr := h.rad x hx
    have ht : Measurable (fun i => if x i = y i then radius (S i) (x i) else
        min (radius (S i) (x i)) (dist (y i) (x i))) :=
      hr.ite (measurableSet_eq_fun hx hy) (hr.min (hy.dist hx))
    convert ht using 1
    funext i
    split
    · rename_i he
      change x i = y i at he
      rw [he,radius,radius,Finset.erase_insert_eq_erase]
    rename_i he
    exact radius_insert he
  have hp := h.product g hg
  have he : Measurable (fun i => if y i ∈ S i then ∏ z ∈ S i, g i z else
      g i (y i) * ∏ z ∈ S i, g i z) := hp.ite (h.member hy) ((hg y hy).mul hp)
  convert he using 1
  funext i
  split
  · rename_i hi
    rw [Finset.insert_eq_of_mem hi]
  rename_i hi
  exact Finset.prod_insert hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
