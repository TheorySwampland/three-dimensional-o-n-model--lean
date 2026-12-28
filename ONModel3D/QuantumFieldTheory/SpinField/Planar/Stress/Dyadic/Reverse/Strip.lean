module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Complete

/-!
# The omitted bonds lie next to the twelve edges

An omitted bond fixes a face and is within the strip width of an
earlier face. Its two endpoints share the remaining coordinate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open Pressure (box_mem_iff)

namespace Strip

/-- Two chosen coordinate faces. Equal axes are allowed as dummy indices. -/
abbrev Route := (Fin 3 × Bool) × Fin 3 × Bool

def height (k : ℕ) (pos : Bool) : ℤ := if pos then 4 * (k : ℤ) else -(4 * (k : ℤ))

def line (k : ℕ) (p : Route) (t : ℤ) : Site :=
  fun j => if j = p.1.1 then height k p.1.2 else if j = p.2.1 then height k p.2.2 else t

variable {k m : ℕ} {e : LatticeBond}

theorem line_norm (p : Route) {t : ℤ} (ht : -(4 * (k : ℤ)) ≤ t) (ht' : t ≤ 4 * k) :
    ‖line k p t‖ = 4 * (k : ℝ) := by
  apply le_antisymm
  · have he : line k p t ∈ box (4 * k) := by
      rw [box_mem_iff]
      intro i
      simp only [line, height]
      split_ifs <;> omega
    simpa using Critical.mem_box_norm.mp he
  · refine le_trans ?_ (norm_le_pi_norm _ p.1.1)
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    have he : |line k p t p.1.1| = 4 * k := by
      simp [line, height]; split <;> simp
    exact_mod_cast he.symm.le

theorem line_distance (k : ℕ) (p : Route) {t s : ℤ} {d : ℕ}
    (ht : s ≤ t) (ht' : t ≤ s + d) :
    ‖line k p t - line k p s‖ ≤ (d : ℝ) := by
  apply Critical.mem_box_norm.mp
  rw [box_mem_iff]
  intro i
  simp only [Pi.sub_apply, line]
  split_ifs <;> omega

private theorem target_same {i : Fin 3} (hi : i ≠ e.2) : target e i = e.1 i := by
  simp [target, Pi.single_eq_of_ne hi]

private theorem coordinates (he : e ∈ crossing (box (4 * k))) :
    (∀ j : Fin 3, j ≠ e.2 → -(4 * (k : ℤ)) ≤ e.1 j ∧ e.1 j ≤ 4 * k) ∧
    (e.1 e.2 = 4 * (k : ℤ) ∨ e.1 e.2 = -(4 * (k : ℤ)) - 1) := by
  rw [crossing_eq, Cut.mem_crossing] at he
  have ht : target e e.2 = e.1 e.2 + 1 := by simp [target]
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [box_mem_iff] at hx hy
    refine ⟨fun j _ => by have := hx j; omega, .inl ?_⟩
    by_contra hl
    apply hy
    intro j
    by_cases h : j = e.2
    · subst j
      have := hx e.2
      omega
    · rw [target_same h]
      exact hx j
  · rw [box_mem_iff] at hx hy
    refine ⟨fun j hj => ?_, .inr ?_⟩
    · have hv := hy j
      rw [target_same hj] at hv
      omega
    by_contra hl
    apply hx
    intro j
    by_cases h : j = e.2
    · subst j
      have := hy e.2
      omega
    · rw [← target_same h]
      exact hy j

private theorem omitted (he : e ∈ crossing (box (4 * k))) (hf : e ∉ faces k m) :
    ∃ j : Fin 3, j < e.2 ∧ 4 * (k : ℤ) < |e.1 j| + (m : ℤ) := by
  by_contra! h
  apply hf
  rcases (coordinates he).2 with hp | hp
  · exact Finset.mem_biUnion.mpr
      ⟨(e.2, true), Finset.mem_univ _, mem_face.mpr ⟨he, rfl, hp, h⟩⟩
  · exact Finset.mem_biUnion.mpr
      ⟨(e.2, false), Finset.mem_univ _, mem_face.mpr ⟨he, rfl, hp, h⟩⟩

private theorem remaining : ∀ i j : Fin 3, j < i → ∃ z : Fin 3,
    z ≠ i ∧ ∀ l : Fin 3, l ≠ i → l ≠ j → l = z := by decide

theorem end_on_strip (hm : 1 ≤ m) (he : e ∈ crossing (box (4 * k))) (hf : e ∉ faces k m) :
    ∃ (p : Route) (t : ℤ), -(4 * (k : ℤ)) ≤ t ∧ t ≤ 4 * k ∧
      ‖e.1 - line k p t‖ ≤ (m : ℝ) ∧ ‖target e - line k p t‖ ≤ (m : ℝ) := by
  obtain ⟨hc, haxis⟩ := coordinates he
  obtain ⟨j, hj, hclose⟩ := omitted he hf
  obtain ⟨z, hz, hz'⟩ := remaining _ _ hj
  have ha : ∃ pos, -(m : ℤ) ≤ e.1 e.2 - height k pos ∧
      e.1 e.2 + 1 - height k pos ≤ m := by
    rcases haxis with h | h
    · refine ⟨true, ?_⟩; simp only [height, ite_true]; omega
    · refine ⟨false, ?_⟩; simp only [height, Bool.false_eq_true, ite_false]; omega
  have hb : ∃ pos, -(m : ℤ) ≤ e.1 j - height k pos ∧ e.1 j - height k pos ≤ m := by
    have hv := hc j hj.ne
    by_cases h : 0 ≤ e.1 j
    · rw [abs_of_nonneg h] at hclose
      refine ⟨true, ?_⟩; simp only [height, ite_true]; omega
    · rw [abs_of_neg (lt_of_not_ge h)] at hclose
      refine ⟨false, ?_⟩; simp only [height, Bool.false_eq_true, ite_false]; omega
  obtain ⟨s, hs⟩ := ha
  obtain ⟨b, hbj⟩ := hb
  let p : Route := ((e.2, s), j, b)
  have hc' (l : Fin 3) :
      (-(m : ℤ) ≤ e.1 l - line k p (e.1 z) l ∧ e.1 l - line k p (e.1 z) l ≤ m) ∧
      (-(m : ℤ) ≤ target e l - line k p (e.1 z) l ∧ target e l - line k p (e.1 z) l ≤ m) := by
    by_cases hlo : l = e.2
    · subst l
      simp only [line, p, ite_true, target, Pi.add_apply, Pi.single_eq_same]
      omega
    rw [target_same hlo]
    simp only [line, p, ite_eq_right hlo]
    by_cases hlj : l = j
    · subst l
      rw [ite_eq_left rfl]
      exact ⟨hbj, hbj⟩
    · rw [ite_eq_right hlj, hz' l hlo hlj]
      omega
  refine ⟨p, e.1 z, (hc z hz).1, (hc z hz).2, ?_, ?_⟩
  · exact Critical.mem_box_norm.mp ((box_mem_iff _ _).mpr fun l => (hc' l).1)
  · exact Critical.mem_box_norm.mp ((box_mem_iff _ _).mpr fun l => (hc' l).2)

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
