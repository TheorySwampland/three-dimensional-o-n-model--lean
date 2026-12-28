module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word

/-!
# Lattice sums for a three-point angular flux

The number of samples and all three centers may vary. A uniform
first absolute moment of the quadrature weights and a common positive
separation are enough to replace an insertion by a null equivalent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

variable {r : ℕ} {X X' Y Z' : Observable} {x : Fin 3 → Site} {C : ℝ}

def triple (ν : ProbabilityMeasure (SpinConfiguration 2))
    (X Y Z : Observable) (x : Fin 3 → Site) : ℝ :=
  ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) * Y (QFTInfra.Lattice.MaximalCorrelation.translate (x 1) σ) *
    Z (QFTInfra.Lattice.MaximalCorrelation.translate (x 2) σ) ∂ν.toMeasure

theorem triple_sub (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hX' : IsBoundedObservable X')
    (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z') (x : Fin 3 → Site) :
    triple ν (X - X') Y Z' x = triple ν X Y Z' x - triple ν X' Y Z' x := by
  have hi {F : Observable} (hF : IsBoundedObservable F) :=
    (((hF.translate (x 0)).mul (hY.translate (x 1))).mul (hZ.translate (x 2))).integrable ν
  simp only [triple, Pi.sub_apply, sub_mul]
  exact integral_sub (hi hX) (hi hX')

theorem triple_bound (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hw : WallBound ν x r C) (ha : Apart x r)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z')
    (hx : DependsOn X (box r : Set Site)) (hy : DependsOn Y (box r : Set Site))
    (hz : DependsOn Z' (box r : Set Site)) :
    |triple ν X Y Z' x| ≤ C * (prediction X r * prediction Y r * prediction Z' r) := by
  have hb : ∀ i, IsBoundedObservable (![X,Y,Z'] i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  have hd : ∀ i, DependsOn (![X,Y,Z'] i) (box r : Set Site) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  simpa only [triple, boxWord, Fin.prod_univ_three, mul_assoc] using! hw.estimate hν hr ha hb hd

structure Contour (n : ℕ → ℕ) where
  faces : ℕ
  active : Fin faces → PointSource n
  cubic : ∀ i, (active i).Degree 3
  count : ℕ → ℕ
  index : ∀ j, Fin (count j) → Fin faces
  sites : ∀ j, Fin (count j) → Fin 3 → Site
  weight : ∀ j, Fin (count j) → ℝ
  mass : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∑ i, |weight j i| ≤ C
  apart : ∃ u : ℝ, 0 < u ∧ ∀ᶠ j in atTop, ∀ i, Apart (sites j i) ⌊u * n j⌋₊

namespace Contour

variable {U V F : PointSource n}

def integral (P : Contour n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : PointSource n) (j : ℕ) (X : Observable) : ℝ :=
  ∑ i, P.weight j i * triple ν X ((P.active (P.index j i)).X j) (Y.X j) (P.sites j i)

theorem integral_sub (P : Contour n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : PointSource n) (j : ℕ)
    (hX : IsBoundedObservable X) (hX' : IsBoundedObservable X') :
    P.integral ν Y j (X - X') = P.integral ν Y j X - P.integral ν Y j X' := by
  rw [integral, integral, integral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [triple_sub ν hX hX' ((P.active (P.index j i)).bounded j) (Y.bounded j), mul_sub]

end Contour

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
