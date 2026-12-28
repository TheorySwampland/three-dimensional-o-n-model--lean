module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Product

/-! Bounds for joint report scores with two internal components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

variable {ν : ProbabilityMeasure Ω} {c B : ℝ}
    {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}

/-- Dimension-free cost of a single displacement derivative. -/
def scoreCost (c B : ℝ) (d : ℕ) : ℝ :=
  let m := momentCost c B (2 * d)
  let a := 2 ^ (2 * d) * (1 + m) + m
  2 ^ d * (a + a)

theorem scoreCost_pos (hc : 0 < c) (hB : 1 ≤ B) (d : ℕ) : 0 < scoreCost c B d := by
  have := momentCost_pos hc hB (2 * d)
  dsimp only [scoreCost]
  positivity

theorem score_bound (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ k, Controlled ν c B (S k)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (y : I × Fin 2 → ℝ) (i : I) (b : Axis) (d : ℕ) :
    Bound ν S y (score S V y i b) d (scoreCost c B d * size y ^ d) := by
  let U (j : Fin 2) (ω : Ω) := (y (i, j) - S (i, j) ω) * V i b j ω
  let m := momentCost c B (2 * d)
  let a := 2 ^ (2 * d) * (1 + m) + m
  have hm := fun k => (hS k).measurable
  have hu (j : Fin 2) : Bound ν S y (U j) d (a * size y ^ d) := by
    have hl := (Bound.coordinate ν hm y (i, j) (2 * d)).sub
      ((hS (i, j)).bound hc hB hS y (2 * d)) hm
    have hs := Bound.mul (d := d) hl ((hV i b j).bound hc hB hS y (2 * d)) hm
    rw [pow_mul (Real.sqrt (size y)), Real.sq_sqrt (size_pos y).le] at hs
    have he : a * size y ^ d =
        2 ^ (2 * d) * (size y ^ d + m * size y ^ d) + m * size y ^ d := by
      dsimp only [a]
      ring
    rw [he]
    exact hs
  have he : score S V y i b = U 0 + U 1 := by
    funext ω
    exact Fin.sum_univ_two _
  rw [he]
  dsimp only [scoreCost]
  rw [mul_assoc, add_mul]
  exact (hu 0).add (hu 1) hm

theorem pair_bound (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ k, Controlled ν c B (S k)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (y : I × Fin 2 → ℝ) (i j : I) (a b : Axis) :
    |posterior ν S y (score S V y i a * score S V y j b)| ≤
      (2 * scoreCost c B 2) * size y ^ 2 := by
  have hm := fun k => (hS k).measurable
  rw [two_mul, add_mul]
  exact (Bound.mul (d := 1) (score_bound hc hB hS hV y i a 2)
    (score_bound hc hB hS hV y j b 2) hm).abs_posterior_le hm

theorem triple_bound (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ k, Controlled ν c B (S k)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (y : I × Fin 2 → ℝ) (i j k : I) (a b e : Axis) :
    |posterior ν S y (score S V y i a * score S V y j b * score S V y k e)| ≤
      (3 * scoreCost c B 3) * size y ^ 3 := by
  have hm := fun u => (hS u).measurable
  have hp := Bound.triple (score_bound hc hB hS hV y i a 3)
    (score_bound hc hB hS hV y j b 3) (score_bound hc hB hS hV y k e 3) hm
  refine (hp.abs_posterior_le hm).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
