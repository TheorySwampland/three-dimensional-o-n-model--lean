module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Stage

/-! # Counting clusters that reach an interface -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

namespace Stage

variable {A U D B : Finset Site} {ω : BondState A} {m : Stage} {x y : Site}

def pick (p : Site → Prop) := if h : ∃ y, p y then h.choose else 0

def name (m : Stage) (ω : BondState A) (x : Site) := pick (m.link ω x)

def reaches (m : Stage) (ω : BondState A) (x : Site) :=
  ∃ y ∈ m.F, m.link ω x y

def arms (m : Stage) (U D : Finset Site) (ω : BondState A) : Finset Site :=
  ((U ∩ D).filter (m.reaches ω)).image (m.name ω)

def hit (m : Stage) (U D : Finset Site) (ω : BondState A) : Prop :=
  (m.arms U D ω).Nonempty

theorem link_name (m : Stage) (ω : BondState A) (x : Site) : m.link ω x (m.name ω x) := by
  have h : ∃ y, m.link ω x y := ⟨x, Band.refl _ _ _⟩
  rw [name, pick, dite_eq_left h]
  exact h.choose_spec

theorem name_eq (h : m.link ω x y) : m.name ω x = m.name ω y :=
  congrArg pick (funext fun _ => propext ⟨fun hv => Band.trans (Band.symm h) hv, Band.trans h⟩)

theorem link_of_name_eq (h : m.name ω x = m.name ω y) : m.link ω x y :=
  Band.trans (show m.link ω x (m.name ω y) by rw [← h]; exact link_name _ _ _)
    (Band.symm (link_name m ω y))

theorem hit_iff :
    m.hit U D ω ↔ ∃ x ∈ U, x ∈ D ∧ m.reaches ω x := by
  simp only [hit, arms, Finset.image_nonempty, Finset.filter_nonempty_iff, Finset.mem_inter]
  aesop

theorem arms_mono (h : B ⊆ U) : m.arms B D ω ⊆ m.arms U D ω :=
  Finset.image_mono _ (Finset.filter_subset_filter _ (Finset.inter_subset_inter h
    (Finset.Subset.refl _)))

theorem arms_union (m : Stage) (U D B : Finset Site) (ω : BondState A) :
    m.arms U (D ∪ B) ω = m.arms U D ω ∪ m.arms U B ω := by
  simp only [arms, Finset.inter_union_distrib_left, Finset.filter_union, Finset.image_union]

theorem arms_first (h : x ∈ U) (hx : x ∈ D) (hr : m.reaches ω x) :
    m.hit U D ω := hit_iff.mpr ⟨x, h, hx, hr⟩

theorem arms_erase (m : Stage) (U D : Finset Site) (ω : BondState A) (x : Site) :
    m.arms U D ω ⊆ insert (m.name ω x) (m.arms (U \ m.component U ω x) D ω) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hy
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hu
  by_cases he : y ∈ m.component U ω x
  · exact Finset.mem_insert.mpr (.inl (name_eq (Finset.mem_filter.mp he).2).symm)
  exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨y,
    Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨h₁, he⟩, h₂⟩, hr⟩, rfl⟩))

theorem arms_erase_miss (h : ¬m.reaches ω x) :
    m.arms U D ω = m.arms (U \ m.component U ω x) D ω := by
  refine Finset.Subset.antisymm ?_ (arms_mono Finset.sdiff_subset)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hy
  have he : y ∉ m.component U ω x := by
    intro he
    obtain ⟨p, hp, hv⟩ := hr
    exact h ⟨p, hp, Band.trans (Finset.mem_filter.mp he).2 hv⟩
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hu
  exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
    ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨h₁, he⟩, h₂⟩, hr⟩, rfl⟩

theorem reaches_iff (h : m.closed U ω) (hx : x ∈ U) :
    m.reaches ω x ↔ (m.component U ω x ∩ m.F).Nonempty := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨h x hx y he, he⟩, hy⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hu, hf⟩ := Finset.mem_inter.mp hy
    exact ⟨y, hf, (Finset.mem_filter.mp hu).2⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
