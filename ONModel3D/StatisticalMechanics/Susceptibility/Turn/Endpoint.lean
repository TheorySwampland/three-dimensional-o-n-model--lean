module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Hat

/-! A positive edge in spatial direction zero has both endpoints in the same
time layer. Each of the four pairs of endpoints gives the same sum after
changing the starting points of the edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold (Side Cube)
open Window (level)

variable {L : Side}

/-- Squared kernel restricted to the spatial band and the far times. -/
def tail (K : Cube L → Cube L → ℝ) (H : Finset (Cube L)) (n : ℕ) (x y : Cube L) : ℝ :=
  if x ∈ H then if n < level (y 2 - x 2) then K x y ^ 2 else 0 else 0

theorem tail_nonneg (K : Cube L → Cube L → ℝ) (H : Finset (Cube L)) (n : ℕ)
    (x y : Cube L) : 0 ≤ tail K H n x y :=
  ite_nonneg (ite_nonneg (sq_nonneg _) le_rfl) le_rfl

theorem sum_tail (K : Cube L → Cube L → ℝ) (H : Finset (Cube L)) (n : ℕ) :
    (∑ x, ∑ y, tail K H n x y) =
      ∑ x ∈ H, ∑ y : Cube L with n < level (y 2 - x 2), K x y ^ 2 := by
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun x => x ∈ H) (f := fun x => ∑ y,
    tail K H n x y) (by
      intro x _ h
      by_contra hx
      exact h (by simp [tail, hx]))]
  have he : (Finset.univ.filter fun x => x ∈ H) = H := by ext; simp
  rw [he]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [tail, hx, ite_true, Finset.sum_filter]

/-- Sum of a kernel on the two choices of endpoint at each edge. -/
def ends (K : Cube L → Cube L → ℝ) (x y : Cube L) : ℝ :=
  K x y + K x (y + Pi.single 0 1) + K (x + Pi.single 0 1) y +
    K (x + Pi.single 0 1) (y + Pi.single 0 1)

theorem sum_ends (K : Cube L → Cube L → ℝ) :
    (∑ x, ∑ y, ends K x y) = 4 * ∑ x, ∑ y, K x y := by
  have h (F : Cube L → ℝ) : ∑ x : Cube L, F (x + Pi.single 0 1) = ∑ x, F x :=
    Equiv.sum_comp (Equiv.addRight (Pi.single 0 1 : Cube L)) F
  simp only [ends, Finset.sum_add_distrib, h, h (fun x => ∑ y, K x y)]
  ring

theorem ends_tail_eq (K : Cube L → Cube L → ℝ) {H : Finset (Cube L)} {n : ℕ}
    {x y : Cube L} (hx : x ∈ H ∧ x + Pi.single 0 1 ∈ H) (hy : n < level (y 2 - x 2)) :
    ends (tail K H n) x y = ends (fun x y => K x y ^ 2) x y := by
  simp [ends, tail, hx.1, hx.2, hy]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
