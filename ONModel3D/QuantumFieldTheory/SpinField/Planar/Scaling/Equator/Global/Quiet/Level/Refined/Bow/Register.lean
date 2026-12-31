module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Choice

/-! Arrange simultaneous alignment of countably many geometric
constructions. A construction only contributes when its frontier
is a finite union of circular pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Set
open Loop (patch)
open Loop.Ratio (radius)
open Transverse (Circles)
open UniqueCFT.Modular.Inclusion (Ground)

def Listed (t : ℝ × ℝ → ℝ) (E : ℝ × ℝ → Set ℂ) : Prop :=
  ∀ z ∈ patch, Circles (frontier (E z)) → Cap.Select.Aligned (radius z) (t z) (E z)

def Register (t : ℝ × ℝ → ℝ) (Y : ℝ × ℝ → Set (Set ℂ)) : Prop :=
  ∀ z ∈ patch, ∀ E ∈ Y z, Cap.Select.Aligned (radius z) (t z) E

def Requires (P : (ℝ × ℝ → ℝ) → Prop) : Prop :=
  ∃ Y, Terminal.Test Y ∧ ∀ t, Register t Y → P t

namespace Requires

variable {P Q : (ℝ × ℝ → ℝ) → Prop}

theorem listed (E : ℝ × ℝ → Set ℂ) : Requires (fun t => Listed t E) := by
  let Y (z : ℝ × ℝ) := {A : Set ℂ | A = E z ∧ Circles (frontier A)}
  refine ⟨Y,fun z _ => ⟨?_,fun _ he => he.2⟩,fun t ht z hz he =>
    ht z hz (E z) ⟨rfl,he⟩⟩
  exact (countable_singleton (E z)).mono fun _ hy => hy.1

theorem mono (h : Requires P) (hQ : ∀ t, P t → Q t) : Requires Q := by
  obtain ⟨Y,hY,hy⟩ := h
  exact ⟨Y,hY,fun t ht => hQ t (hy t ht)⟩

theorem and (h : Requires P) (k : Requires Q) : Requires (fun t => P t ∧ Q t) := by
  obtain ⟨Y,hY,hy⟩ := h
  obtain ⟨Z,hZ,hz⟩ := k
  exact ⟨_,hY.union hZ,fun t ht =>
    ⟨hy t fun z h₁ E h₂ => ht z h₁ E (.inl h₂),hz t fun z h₁ E h₂ => ht z h₁ E (.inr h₂)⟩⟩

theorem all {ι : Type*} [Countable ι] {R : ι → (ℝ × ℝ → ℝ) → Prop}
    (h : ∀ i, Requires (R i)) : Requires (fun t => ∀ i, R i t) := by
  unfold Requires at h
  choose Y hY hy using h
  refine ⟨fun z => ⋃ i, Y i z,?_,fun t ht i => hy i t fun z hz E he =>
    ht z hz E (mem_iUnion_of_mem i he)⟩
  intro z hz
  refine ⟨countable_iUnion fun i => (hY i z hz).1,?_⟩
  intro E he
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact (hY i z hz).2 E hi

theorem adapted (h : Requires P) :
    ∃ Y, Terminal.Test Y ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ},
      Terminal.Adapted G x t Y → P t := by
  obtain ⟨Y,hY,hy⟩ := h
  exact ⟨Y,hY,fun h => hy _ h.2⟩

end Requires

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
