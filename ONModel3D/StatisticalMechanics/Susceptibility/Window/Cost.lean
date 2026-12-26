module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Neighbor

/-! Apply the two-mark estimate inside the band. The two offsets of one
lattice spacing are handled before summing the endpoint choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold
open Susceptibility.Torus (frame)
open Susceptibility.Path (near)

variable {N : ℕ+} {D c₀ M : ℝ} {L : Side} {n : ℕ} {H H' : Finset (Cube L)}
  {f : Cube L → ℝ} (G : Torus.Data N D)

/-- The enlarged short-time two-point weight. -/
def weighted (f : Cube L → ℝ) (n : ℕ) (x y : Cube L) : ℝ :=
  Scale.weight n (Kernel.lift (y-x)) * (frame G L).T f x y

theorem weighted_nonneg (f : Cube L → ℝ) (n : ℕ) (x y : Cube L) :
    0 ≤ weighted G f n x y :=
  mul_nonneg (Scale.weight_nonneg _ _) (Probe.T_nonneg _ _ _ _)

theorem mark_le (hB : Path.Budget (frame G L) f)
    (hc : 0 < c₀) (hdiag : ∀ x, c₀ ≤ (frame G L).T f x x) (hn : 0 < n)
    (hH : ∀ x ∈ H, near (frame G L) x ⊆ H') (hM : ∀ x ∈ H', (frame G L).m f x ≤ M)
    {x y : Cube L} (hx : x ∈ H) (hy : y ∈ strip H n x) :
    Path.cost (frame G L) f x y * (weight n (radius (y-x)))^2 ≤
      4 * Path.bound D c₀ * M^2 *
        ∑ z ∈ near (frame G L) x, ∑ u ∈ near (frame G L) y, weighted G f n z u := by
  have h₁ := hB.cost_le hdiag hc x y M
    (fun z hz => hM z (hH x hx hz)) (fun z hz => hM z (hH y (Finset.mem_filter.mp hy).1 hz))
  apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans
  have h₂ := Path.bound_nonneg (frame G L).nonneg hc
  rw [show 4 * Path.bound D c₀ * M^2 = (Path.bound D c₀ * M^2) * 4 by ring,
    mul_assoc (Path.bound D c₀ * M^2), mul_assoc (Path.bound D c₀ * M^2) 4]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h₂ (sq_nonneg _))
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun u hu => ?_
  rw [weighted, ← mul_assoc, mul_comm ((frame G L).T f z u)]
  exact mul_le_mul_of_nonneg_right (enlarge hn hy (near_radius G hz) (near_radius G hu))
    (Probe.T_nonneg _ _ _ _)

theorem mark_sum_le (hB : Path.Budget (frame G L) f)
    (hc : 0 < c₀) (hdiag : ∀ x, c₀ ≤ (frame G L).T f x x) (hn : 0 < n)
    (hH : ∀ x ∈ H, ∀ y, radius (y-x) ≤ 1 → y ∈ H')
    (hM : ∀ x ∈ H', (frame G L).m f x ≤ M) :
    (∑ x ∈ H, ∑ y ∈ strip H n x,
      Path.cost (frame G L) f x y * (weight n (radius (y-x)))^2) ≤
      196 * Path.bound D c₀ * (M^2 * ∑ z ∈ H', ∑ u, weighted G f n z u) := by
  have h₁ : ∀ x ∈ H, near (frame G L) x ⊆ H' :=
    fun x hx y hy => hH x hx y (near_radius G hy)
  have h₂ := Path.bound_nonneg (frame G L).nonneg hc
  apply (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun _ hy =>
    mark_le G hB hc hdiag hn h₁ hM hx hy).trans
  simp only [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (sum_near_pair (frame G L) h₁ (strip H n) (weighted G f n) (weighted_nonneg G f n))
    (by positivity : 0 ≤ 4 * Path.bound D c₀ * M^2)).trans
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
