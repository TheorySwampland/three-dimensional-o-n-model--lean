module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Flip
public import Mathlib.Tactic.Linarith

/-! Transfer the endpoint on an open edge while keeping all spectator pairs distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} [Fintype V] {g : Network V E}
  {w : E → Bool} {x y z : V} {p : List (V × V)}

def number (g : Network V E) (w : E → Bool) (p : List (V × V)) : ℝ :=
  if g.Pairs w p then g.multiplicity w else 0

theorem number_nonneg (g : Network V E) (w : E → Bool) (p : List (V × V)) :
    0 ≤ g.number w p := by
  unfold number
  split
  · exact g.multiplicity_nonneg _
  · exact le_rfl

theorem number_le {p q : List (V × V)} (h : g.Pairs w p → g.Pairs w q) :
    g.number w p ≤ g.number w q := by
  by_cases hp : g.Pairs w p
  · rw [number, number, ite_eq_left hp, ite_eq_left (h hp)]
  · rw [number, ite_eq_right hp]
    exact number_nonneg _ _ _

theorem Linked.number_eq (h : g.Linked w x y) (z : V) (p : List (V × V)) :
    g.number w ((x, z) :: p) = g.number w ((y, z) :: p) := by
  simp only [number, h.head]

variable [DecidableEq E] {e : E}

theorem redundant_number (h : g.Linked w (g.left e) (g.right e)) (p : List (V × V)) :
    g.number (Function.update w e true) p = g.number w p := by
  simp only [number, redundant h, mult_redundant h]

omit [Fintype V] [DecidableEq E] in
theorem Ends.linked (he : g.Ends e x y) : g.Linked w x y ↔ g.Linked w (g.left e) (g.right e) := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨Linked.symm, Linked.symm⟩

/-- A new edge can transport the marked endpoint. The other prescribed
pairs remain on their own components. -/
theorem Ends.merge_le (he : g.Ends e x y) (w : E → Bool) (z : V) (p : List (V × V)) :
    2 * g.number (Function.update w e true) ((x, z) :: p) ≤
      g.number w ((x, z) :: p) + g.number w ((y, z) :: p) := by
  by_cases h : g.Linked w x y
  · rw [redundant_number (he.linked.mp h), h.number_eq z p, two_mul]
  by_cases h' : g.Pairs (Function.update w e true) ((x, z) :: p)
  · rw [number, ite_eq_left h', mult_merge (mt he.linked.mpr h)]
    rcases he.delete h' with hx | hy
    · rw [number, ite_eq_left hx]
      exact le_add_of_nonneg_right (number_nonneg _ _ _)
    · rw [add_comm, number, ite_eq_left hy]
      exact le_add_of_nonneg_right (number_nonneg _ _ _)
  · rw [number, ite_eq_right h', mul_zero]
    exact add_nonneg (number_nonneg _ _ _) (number_nonneg _ _ _)

theorem Ends.merge_eq (he : g.Ends e x y) (w : E → Bool) (z : V) :
    2 * g.number (Function.update w e true) [(x, z)] =
      g.number w [(x, z)] + g.number w [(y, z)] := by
  by_cases h : g.Linked w x y
  · rw [redundant_number (he.linked.mp h), h.number_eq z [], two_mul]
  have hm := mult_merge (mt he.linked.mpr h)
  by_cases hx : g.Pairs w [(x, z)]
  · have hy : ¬g.Pairs w [(y, z)] :=
      fun hy => h ((pairs_one.mp hx).trans (pairs_one.mp hy).symm)
    simp only [number, he.single, hx, hy, true_or, ↓reduceIte, hm, add_zero]
  · by_cases hy : g.Pairs w [(y, z)]
    · simp only [number, he.single, hx, hy, or_true, ↓reduceIte, hm, zero_add]
    · simp only [number, he.single, hx, hy, or_self, ↓reduceIte, mul_zero, add_zero]

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
