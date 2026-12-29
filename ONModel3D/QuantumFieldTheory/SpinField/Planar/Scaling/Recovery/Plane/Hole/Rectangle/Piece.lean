module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The top and bottom strips of the large frame span its full width.
The two side pieces occupy the remaining central band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle

open Finset UniqueCFT.Entropy

inductive Side where
  | top
  | bottom
  | left
  | right
  deriving DecidableEq, Fintype

def lower (u v : ℂ) (δ M : ℝ) : Side → ℂ
  | .top => ⟨-M, v.im + δ⟩
  | .bottom => ⟨-M, -M⟩
  | .left => ⟨-M, u.im - δ⟩
  | .right => ⟨v.re + δ, u.im - δ⟩

def upper (u v : ℂ) (δ M : ℝ) : Side → ℂ
  | .top => ⟨M, M⟩
  | .bottom => ⟨M, u.im - δ⟩
  | .left => ⟨u.re - δ, v.im + δ⟩
  | .right => ⟨M, v.im + δ⟩

def hole (r : ℕ → ℝ) (u v : ℂ) (δ M w : ℝ) (j : Side) (i : ℕ) : Finset Sweep.Site :=
  inset (r i) (lower u v δ M j) (upper u v δ M j) w

def buffer (r : ℕ → ℝ) (u v : ℂ) (δ M w : ℝ) (j : Side) (i : ℕ) : Finset Sweep.Site :=
  inset (r i) (lower u v δ M j) (upper u v δ M j) (2 * w / 3)

def collar (r : ℕ → ℝ) (u v : ℂ) (δ M w : ℝ) (j : Side) (i : ℕ) : Finset Sweep.Site :=
  buffer r u v δ M w j i \ hole r u v δ M w j i

def bufferArea (u v : ℂ) (δ M w : ℝ) (j : Side) : Set ℂ :=
  Local.rectangle (shift (lower u v δ M j) (2 * w / 3))
    (shift (upper u v δ M j) (-(2 * w / 3)))

variable {r : ℕ → ℝ} {u v : ℂ} {δ M w : ℝ} {i : ℕ} {j : Side} {x : Sweep.Site}

theorem mem_hole (hr : 0 < r i) :
    x ∈ hole r u v δ M w j i ↔ ∀ d,
      coord (lower u v δ M j) d + w ≤ (x d : ℝ) / r i ∧
        (x d : ℝ) / r i ≤ coord (upper u v δ M j) d - w :=
  mem_inset hr

theorem mem_buffer (hr : 0 < r i) :
    x ∈ buffer r u v δ M w j i ↔ ∀ d,
      coord (lower u v δ M j) d + 2 * w / 3 ≤ (x d : ℝ) / r i ∧
        (x d : ℝ) / r i ≤ coord (upper u v δ M j) d - 2 * w / 3 :=
  mem_inset hr

theorem mem_bufferArea (hr : 0 < r i) :
    x ∈ buffer r u v δ M w j i ↔ point (r i) x ∈ bufferArea u v δ M w j :=
  mem_inset_rectangle hr

theorem hole_subset_buffer (hr : 0 < r i) (hw : 0 ≤ w) :
    hole r u v δ M w j i ⊆ buffer r u v δ M w j i := by
  exact inset_anti hr _ _ (by linarith only [hw])

theorem hole_union_collar (hr : 0 < r i) (hw : 0 ≤ w) :
    hole r u v δ M w j i ∪ collar r u v δ M w j i = buffer r u v δ M w j i :=
  union_sdiff_of_subset (hole_subset_buffer hr hw)

/-- The two regions lie in opposite open half planes bounded by
one coordinate line. -/
def LineSeparated (A B : Set ℂ) : Prop :=
  ∃ d : Fin 2, ∃ z : ℝ,
    ((∀ a ∈ A, coord a d < z) ∧ (∀ b ∈ B, z < coord b d)) ∨
    ((∀ b ∈ B, coord b d < z) ∧ (∀ a ∈ A, z < coord a d))

theorem line_of_endpoints {a b c d : ℂ}
    (h : ∃ k : Fin 2, coord b k < coord c k ∨ coord d k < coord a k) :
    LineSeparated (Local.rectangle a b) (Local.rectangle c d) := by
  obtain ⟨k, h | h⟩ := h
  · refine ⟨k, (coord b k + coord c k) / 2, Or.inl ⟨?_, ?_⟩⟩
    · exact fun x hx => ((mem_rectangle_coord.mp hx k).2).trans_lt (by linarith)
    · exact fun x hx => (show _ < coord c k by linarith).trans_le (mem_rectangle_coord.mp hx k).1
  · refine ⟨k, (coord d k + coord a k) / 2, Or.inr ⟨?_, ?_⟩⟩
    · exact fun x hx => ((mem_rectangle_coord.mp hx k).2).trans_lt (by linarith)
    · exact fun x hx => (show _ < coord a k by linarith).trans_le (mem_rectangle_coord.mp hx k).1

/-- Every buffered piece has a coordinate line strictly separating
it from the original rectangle. -/
theorem buffer_line (hδ : 0 < δ) (hw : 0 ≤ w) (j : Side) :
    LineSeparated (Local.rectangle u v) (bufferArea u v δ M w j) := by
  apply line_of_endpoints
  cases j
  · refine ⟨1, Or.inl ?_⟩
    change v.im < v.im + δ + 2 * w / 3
    linarith only [hδ, hw]
  · refine ⟨1, Or.inr ?_⟩
    change u.im - δ + -(2 * w / 3) < u.im
    linarith only [hδ, hw]
  · refine ⟨0, Or.inr ?_⟩
    change u.re - δ + -(2 * w / 3) < u.re
    linarith only [hδ, hw]
  · refine ⟨0, Or.inl ?_⟩
    change v.re < v.re + δ + 2 * w / 3
    linarith only [hδ, hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle
end
