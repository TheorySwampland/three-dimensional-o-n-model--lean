module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Finite

/-! Pass the local zero-field comparison to the lattice. Only the finite
weak-field region has to be embedded injectively. For the positive-field
side an upper bound with a known limit suffices. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open Filter PhaseDiagram.Threshold
open scoped Topology

theorem local_limit (S : Finset Site) {q : Site → Site → ℝ}
    {Q : ∀ L : Side, Cube L → Cube L → ℝ}
    (hq : ∀ x ∈ S, ∀ y ∈ S,
      Tendsto (fun L => Q L (project L x) (project L y)) atTop (𝓝 (q x y))) :
    Tendsto (fun L => pair (S.image (project L)) (periodic 0 L) (Q L)) atTop
      (𝓝 (pair S G q)) := by
  have ht : Tendsto (fun L : Side => ∑ x ∈ S, ∑ y ∈ S,
      periodic 0 L (project L (y-x)) * Q L (project L x) (project L y))
      atTop (𝓝 (pair S G q)) :=
    tendsto_finsetSum _ fun x hx => tendsto_finsetSum _ fun y hy =>
      (tendsto_G (y-x)).mul (hq x hx y hy)
  refine ht.congr' ?_
  filter_upwards [Kernel.eventually_injOn S] with L hL
  simp only [pair, Finset.sum_image hL, map_sub]

theorem pair_nonneg {V : Type} [AddCommGroup V] (S : Finset V)
    {K : V → ℝ} {q : V → V → ℝ} (hK : ∀ z, 0 ≤ K z) (hq : ∀ x y, 0 ≤ q x y) :
    0 ≤ pair S K q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hK _) (hq _ _)

theorem local_le {C h : ℝ} (hC : 0 < C) (hr : Ray.Estimate C) (hh : 0 < h)
    (S : Finset Site) {f : Site → ℝ} {F : ∀ L : Side, Cube L → ℝ}
    (hf : ∀ x ∈ S, Tendsto (fun L => F L (project L x)) atTop (𝓝 (f x)))
    {b : Side → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hu : ∀ L, pair Finset.univ (periodic h L) (gap (F L)) ≤ b L) :
    pair S G (gap f) ≤ C * (1 + h^2 * pair S G (fun _ _ => 1)) * B := by
  have ha := local_limit S (Q := fun L => gap (F L)) (q := gap f)
    (fun x hx y hy => ((hf x hx).sub (hf y hy)).pow 2)
  have ht := local_limit S (Q := fun _ _ _ => 1) (q := fun _ _ => 1)
    (fun _ _ _ _ => tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' ha
    ((((ht.const_mul (h^2)).const_add 1).const_mul C).mul hb) fun L => ?_
  apply (finite hr hh (S.image (project L)) (F L)).trans
  have h₁ := pair_nonneg (S.image (project L)) (q := fun _ _ => 1)
    (periodic_nonneg 0 L) (fun _ _ => zero_le_one)
  exact mul_le_mul_of_nonneg_left (hu L) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
