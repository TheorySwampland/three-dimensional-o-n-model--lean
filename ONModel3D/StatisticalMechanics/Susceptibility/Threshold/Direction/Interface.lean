module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The two separated kernels and their insertions in the planar threshold
argument. All four limits refer to the same sequence of lattice spacings.
The first argument of a three-point function is the insertion position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter
open scoped Topology

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Pair := Point → Point → ℝ
abbrev Triple := Point → Point → Point → ℝ

def axis (d : Fin 3) : Point := EuclideanSpace.single d 1

/-- Symmetric difference at the first magnetic point. Only the insertion moves. -/
def difference (f : Triple) (x z e : Point) (r a : ℝ) : ℝ :=
  (f (x + r • e) x z - f (x - r • e) x z) / (2 * r * a)

/-- The two normalized differences use one and the same sequence and coefficient.
No differentiability in the insertion position is required. -/
def Slopes (m l : Pair) (f h : Triple) (x z e : Point) : Prop :=
  ∃ (r A : ℕ → ℝ) (c : ℝ), (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧ 0 < c ∧
    Tendsto (fun j => difference f x z e (r j) (A j)) atTop
      (𝓝 (c * fderiv ℝ (fun u => m u z) x e)) ∧
    Tendsto (fun j => difference h x z e (r j) (A j)) atTop
      (𝓝 (c * fderiv ℝ (fun u => l u z) x e))

/-- The off-diagonal regularity and the transfer of the two directional differences. -/
structure Transfer (m l : Pair) (f h : Triple) : Prop where
  pos : ∀ x z, x ≠ z → 0 < m x z
  diff_m : ∀ x z, x ≠ z → DifferentiableAt ℝ (fun u => m u z) x
  diff_l : ∀ x z, x ≠ z → DifferentiableAt ℝ (fun u => l u z) x
  small : ∀ z, Tendsto (fun x => l x z / m x z) (𝓝[≠] z) (𝓝 0)
  slopes : ∀ x z, x ≠ z → ∀ d, Slopes m l f h x z (axis d)

/-- A normalized detector on a fixed separated set. The positions may depend on
the mesh and include rounding. The weight includes the change of magnetic units. -/
def Window (l : Pair) : Prop :=
  ∃ (ι : Type) (K : Set (Point × Point)) (L : ℕ → Pair) (s : ℕ → Finset ι)
      (p : ℕ → ι → Point × Point) (w : ℕ → ι → ℝ) (C : ℝ),
    (∀ q ∈ K, q.1 ≠ q.2) ∧
    TendstoUniformlyOn (fun i => Function.uncurry (L i)) (Function.uncurry l) atTop K ∧
    (∀ᶠ i in atTop, ∀ k ∈ s i, p i k ∈ K) ∧
    (∀ᶠ i in atTop, ∑ k ∈ s i, |w i k| ≤ C) ∧
    Tendsto (fun i => ∑ k ∈ s i, w i k * L i (p i k).1 (p i k).2) atTop (𝓝 1)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
