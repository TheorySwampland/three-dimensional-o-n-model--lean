module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Orientation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Scene
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both subfamilies and their union after omitting the mark remain legal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

structure Cut (A B : ℝ) (w : Family) (s : Sphere) (k : ℕ) (a : Fin w.1) : Prop where
  ratio : Ratio A B
  legal : Legal A B w.2
  mark : MarkAt B s k (w.2 a)

namespace Cut

variable {a : Fin w.1} (h : Cut A B w s k a)

include h

theorem inner {b : Fin w.1} (hb : (s,w.2 b) ∈ lowSet) :
    Fragment A B (lowItem B s (w.2 b)) (w.2 b) ∧ Inside A B s (lowItem B s (w.2 b)) := by
  by_cases he : b = a
  · subst b
    exact ⟨(h.mark.low h.ratio hb).1,(h.mark.low h.ratio hb).2.1⟩
  have hi := (h.mark.position h.ratio (h.legal he)).resolve_right
    (fun ho => (ho.mem h.ratio).1 hb)
  rw [hi.low h.ratio]
  exact ⟨Fragment.refl _ _ _,hi⟩

theorem outer {b : Fin w.1} (hb : (s,w.2 b) ∈ highSet B) :
    Fragment A B (highItem B h.ratio.base s (w.2 b)) (w.2 b) ∧
      Outside A B s (highItem B h.ratio.base s (w.2 b)) := by
  by_cases he : b = a
  · subst b
    exact ⟨(h.mark.high h.ratio hb).1,(h.mark.high h.ratio hb).2.1⟩
  have ho := (h.mark.position h.ratio (h.legal he)).resolve_left
    (fun hi => (hi.mem h.ratio).2 hb)
  rw [ho.high h.ratio]
  exact ⟨Fragment.refl _ _ _,ho⟩

theorem left (i : Fin (innerPart B s w).1) :
    ∃ b : Fin w.1, (s,w.2 b) ∈ lowSet ∧ (innerPart B s w).2 i = lowItem B s (w.2 b) ∧
      Fragment A B ((innerPart B s w).2 i) (w.2 b) ∧ Inside A B s ((innerPart B s w).2 i) := by
  obtain ⟨b,hb,he⟩ := sieve_spec (T := lowSet) (p := s) (w := w) (lowItem B) i
  exact ⟨b,hb,he,he.symm ▸ h.inner hb⟩

theorem right (i : Fin (outerPart B h.ratio.base s w).1) :
    ∃ b : Fin w.1, (s,w.2 b) ∈ highSet B ∧
      (outerPart B h.ratio.base s w).2 i = highItem B h.ratio.base s (w.2 b) ∧
      Fragment A B ((outerPart B h.ratio.base s w).2 i) (w.2 b) ∧
      Outside A B s ((outerPart B h.ratio.base s w).2 i) := by
  obtain ⟨b,hb,he⟩ := sieve_spec (T := highSet B) (p := s) (w := w) (highItem B h.ratio.base) i
  exact ⟨b,hb,he,he.symm ▸ h.outer hb⟩

theorem inner_legal : Legal A B (innerPart B s w).2 :=
  sieve_legal (p := s) (T := lowSet) h.ratio.pos.le h.legal (lowItem B)
    fun _ hb => (h.inner hb).1

theorem outer_legal : Legal A B (outerPart B h.ratio.base s w).2 :=
  sieve_legal (p := s) (T := highSet B) h.ratio.pos.le h.legal (highItem B h.ratio.base)
    fun _ hb => (h.outer hb).1

theorem inside (i : Fin (innerPart B s w).1) : Inside A B s ((innerPart B s w).2 i) := by
  obtain ⟨_,_,_,_,hi⟩ := h.left i
  exact hi

theorem outside (i : Fin (outerPart B h.ratio.base s w).1) :
    Outside A B s ((outerPart B h.ratio.base s w).2 i) := by
  obtain ⟨_,_,_,_,hi⟩ := h.right i
  exact hi

theorem unmark_legal : Legal A B (unmark B h.ratio.base s w).2 :=
  Legal.join h.inner_legal h.outer_legal fun i j =>
    ((h.inside i).smallAt h.ratio).free (h.outside j)

theorem iff_left {x : Item} :
    (∃ i, (innerPart B s w).2 i = x) ↔
      (∃ b, Within A B (w.2 b) (w.2 a) ∧ w.2 b = x) ∨
      ((s,w.2 a) ∈ lowSet ∧ lowItem B s (w.2 a) = x) := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨b,hb,he,_,_⟩ := h.left i
    by_cases hba : b = a
    · subst b; exact Or.inr ⟨hb,he.symm⟩
    have hi := (h.mark.position h.ratio (h.legal hba)).resolve_right
      (fun ho => (ho.mem h.ratio).1 hb)
    exact Or.inl ⟨b,(h.mark.within_iff h.ratio (h.legal hba)).mpr hi,(he.trans (hi.low h.ratio)).symm⟩
  rintro (⟨b,hb,rfl⟩|⟨hb,rfl⟩)
  · have hba : b ≠ a := fun he => by subst b; exact within_excludes h.ratio hb hb
    have hi := (h.mark.within_iff h.ratio (h.legal hba)).mp hb
    simpa only [hi.low h.ratio] using! sieve_mem (lowItem B) (hi.mem h.ratio).1
  exact sieve_mem (lowItem B) hb

theorem iff_right {x : Item} :
    (∃ i, (outerPart B h.ratio.base s w).2 i = x) ↔
      (∃ b, b ≠ a ∧ ¬Within A B (w.2 b) (w.2 a) ∧ w.2 b = x) ∨
      ((s,w.2 a) ∈ highSet B ∧ highItem B h.ratio.base s (w.2 a) = x) := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨b,hb,he,_,_⟩ := h.right i
    by_cases hba : b = a
    · subst b; exact Or.inr ⟨hb,he.symm⟩
    have ho := (h.mark.position h.ratio (h.legal hba)).resolve_left
      (fun hi => (hi.mem h.ratio).2 hb)
    exact Or.inl ⟨b,hba,(h.mark.outside_iff h.ratio (h.legal hba)).mpr ho,
      (he.trans (ho.high h.ratio)).symm⟩
  rintro (⟨b,hba,hb,rfl⟩|⟨hb,rfl⟩)
  · have ho := (h.mark.outside_iff h.ratio (h.legal hba)).mp hb
    simpa only [ho.high h.ratio] using! sieve_mem (highItem B h.ratio.base) (ho.mem h.ratio).2
  exact sieve_mem (highItem B h.ratio.base) hb

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
