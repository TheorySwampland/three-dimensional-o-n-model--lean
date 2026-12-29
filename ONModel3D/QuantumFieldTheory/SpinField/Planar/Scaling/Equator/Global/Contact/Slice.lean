module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Graph.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Partition
import Mathlib.Tactic.Linarith

/-! A vertical slice of the tube is the graph of the clipped chord.
Keeping the part beyond a vertical line joins this graph to the disk
at a single, possibly discontinuous, cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

namespace Slice

open Graph

variable {r v w d e x y : ℝ} {z : ℂ}

theorem swap (hx : 0 ≤ x) : x < chord r y ↔ |y| < Graph.arc r x :=
  Step.chord_switch (z := ⟨0,y⟩) hx

theorem inside (hr : 0 < r) (h : |y| < Graph.arc r x) : |y| < r := by
  rw [Graph.arc,Real.lt_sqrt (abs_nonneg _)] at h
  by_contra! he
  have hs := pow_le_pow_left₀ hr.le he 2
  linarith only [hs,h,sq_nonneg x]

theorem disk (hr : 0 < r) (hx : 0 ≤ z.re) :
    z ∈ D r ↔ |z.im| < Graph.arc r z.re := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (swap hx).mp (by simpa only [zero_add] using h)
  intro h
  have hy := inside hr h
  have hh := (swap hx).mpr h
  exact ⟨hy,by linarith only [hx,chord_pos hy],by simpa only [zero_add] using hh⟩

theorem tube_iff (hr : 0 < r) (hx : 0 ≤ z.re) :
    z ∈ tube r 0 (v*r) ↔ |z.im| < roof r v z.re := by
  rw [roof,← swap (le_max_left _ _),max_lt_iff]
  constructor
  · rintro ⟨hy,_,h⟩
    exact ⟨chord_pos hy,by linarith only [h]⟩
  intro h
  have hh := (swap (r := r) (y := z.im) (x := max 0 (z.re - v*r))
    (le_max_left ..)).mp (max_lt h.1 h.2)
  exact ⟨inside hr hh,by linarith only [h.1,hx],by linarith only [h.2]⟩

theorem cut (hr : 0 < r) (hv : 0 ≤ v) (hx : 0 ≤ z.re) :
    z ∈ D r ∪ right r v d ↔ |z.im| < patch r v d z.re := by
  rw [patch]
  split_ifs with h
  · rw [← tube_iff hr hx]
    have ht : D r ⊆ tube r 0 (v*r) := tube_mono le_rfl (mul_nonneg hv hr.le) r
    constructor
    · rintro (hd|hz)
      · exact ht hd
      exact hz.1.1
    intro ht'
    by_cases hd : z ∈ D r
    · exact Or.inl hd
    exact Or.inr ⟨⟨ht',hd⟩,h⟩
  rw [← disk hr hx]
  exact ⟨fun hz => hz.resolve_right (fun hh => h hh.2),Or.inl⟩

theorem front_neg (h : z ∈ front r w) : z.re < 0 := by
  by_contra! hx
  exact h.2 ⟨h.1.1,by linarith only [chord_pos h.1.1,hx],h.1.2.2⟩

theorem back_pos (h : z ∈ back r v) : 0 < z.re := by
  by_contra! hx
  exact h.2 ⟨h.1.1,h.1.2.1,by linarith only [chord_pos h.1.1,hx]⟩

theorem rise (hr : 0 < r) (h : z ∈ band r v d e) :
    e*r ≤ z.re ∧ z.re < d*r ∧ Graph.arc r z.re ≤ |z.im| ∧ |z.im| < roof r v z.re := by
  have hx := (back_pos h.1.1).le
  exact ⟨h.1.2,lt_of_not_ge fun he => h.2 ⟨h.1.1,he⟩,
    le_of_not_gt fun hm => h.1.1.2 ((disk hr hx).mpr hm),
    (tube_iff hr hx).mp h.1.1.1⟩

theorem apart (r v d e : ℝ) : Disjoint (D r ∪ right r v d) (band r v d e) :=
  disjoint_left.mpr fun _ h ha => h.elim ha.1.1.2 ha.2

theorem far (r v d e w : ℝ) : Disjoint (band r v d e) (front r w) :=
  disjoint_left.mpr fun _ h ha => (back_pos h.1.1).not_gt (front_neg ha)

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
