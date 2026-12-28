module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Union

/-!
# Revealing complete clusters of a fixed color

A history determines the bonds outside the remaining set and leaves
all the bonds wholly inside it unobserved. One more revealed cluster
preserves both properties.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

structure Stage where
  s : ℕ
  L : ℕ
  i : Fin 2
  V : Finset Site
  F : Finset Site

variable {A U U' : Finset Site} {x y z : Site} {ω τ : BondState A}
    {H : Finset (BondState A)}

namespace Stage

variable (m : Stage)

def link (ω : BondState A) := connected (Band.record m.s m.L ω) m.i

def component (U : Finset Site) (ω : BondState A) (x : Site) :=
  U.filter (m.link ω x)

def agrees (U : Finset Site) (ω τ : BondState A) : Prop :=
  ∀ e : ↥(internalBonds A), ¬ (e.val.1 ∈ U ∧ target e.val ∈ U) → ω m.i e = τ m.i e

def closed (U : Finset Site) (ω : BondState A) : Prop :=
  ∀ x ∈ U, ∀ y, m.link ω x y → y ∈ U

structure Valid (U : Finset Site) (H : Finset (BondState A)) : Prop where
  subset : U ⊆ m.V
  stable : ∀ ω ∈ H, ∀ τ, m.agrees U ω τ → τ ∈ H
  sealed : ∀ ω ∈ H, m.closed U ω

variable {m}

theorem agrees.mono (h : m.agrees U ω τ) (hu : U ⊆ U') : m.agrees U' ω τ :=
  fun e he => h e fun hw => he ⟨hu hw.1, hu hw.2⟩

theorem agrees.symm (h : m.agrees U ω τ) : m.agrees U τ ω := fun e he => (h e he).symm

theorem subset_component (hx : x ∈ U) (h : m.closed U ω)
    (ha : m.agrees (U \ m.component U ω x) ω τ) :
    m.component U τ x ⊆ m.component U ω x := by
  have edge (e : ↥(internalBonds A)) (he : Band.record m.s m.L τ m.i e = true) :
      m.link ω x e.val.1 ↔ m.link ω x (target e.val) := by
    have ht := (Band.record_true _).mp he
    have he' (hn : ¬(e.val.1 ∈ U \ m.component U ω x ∧ target e.val ∈ U \ m.component U ω x)) :
        m.link ω e.val.1 (target e.val) :=
      Relation.EqvGen.rel _ _ ⟨e, (Band.record_true _).mpr ⟨ht.1, (ha e hn).trans ht.2⟩, rfl, rfl⟩
    constructor
    · intro hl
      exact Band.trans hl (he' fun hu => (Finset.mem_sdiff.mp hu.1).2
        (Finset.mem_filter.mpr ⟨h _ hx _ hl, hl⟩))
    · intro hl
      exact Band.trans hl (Band.symm (he' fun hu => (Finset.mem_sdiff.mp hu.2).2
        (Finset.mem_filter.mpr ⟨h _ hx _ hl, hl⟩)))
  intro y hy
  obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hu, (Band.preserve (P := m.link ω x) edge hl).mp (Band.refl _ _ _)⟩

theorem eq_component (hx : x ∈ U) (h : m.Valid U H) (hω : ω ∈ H)
    (ha : m.agrees (U \ m.component U ω x) ω τ) :
    m.component U τ x = m.component U ω x := by
  have h₁ := subset_component hx (h.sealed _ hω) ha
  have hτ := h.stable _ hω _ (ha.mono Finset.sdiff_subset)
  refine Finset.Subset.antisymm h₁ (subset_component hx (h.sealed _ hτ) ?_)
  exact ha.symm.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h₁)

def fiber (m : Stage) (U : Finset Site) (H : Finset (BondState A)) (x : Site) (C : Finset Site) :=
  H.filter fun ω => m.component U ω x = C

theorem Valid.inspect (h : m.Valid U H) (hx : x ∈ U) (C : Finset Site) :
    m.Valid (U \ C) (m.fiber U H x C) := by
  refine ⟨Finset.sdiff_subset.trans h.subset, ?_, ?_⟩
  · intro ω hω τ ha
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hω
    have hτ := h.stable _ h₁ _ (ha.mono Finset.sdiff_subset)
    subst C
    exact Finset.mem_filter.mpr ⟨hτ, eq_component hx h h₁ ha⟩
  · intro ω hω y hy z hl
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hω
    subst C
    obtain ⟨hu, hc⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨h.sealed _ h₁ _ hu _ hl, fun hz => hc ?_⟩
    exact Finset.mem_filter.mpr ⟨hu, Band.trans (Finset.mem_filter.mp hz).2 (Band.symm hl)⟩

theorem card_residual (hx : x ∈ U) (m : Stage) (ω : BondState A) :
    (U \ m.component U ω x).card < U.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hx)).2
    (Finset.mem_filter.mpr ⟨hx, Band.refl _ _ _⟩)⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
