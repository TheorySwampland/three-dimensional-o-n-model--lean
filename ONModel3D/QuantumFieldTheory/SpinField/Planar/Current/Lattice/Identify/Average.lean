module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique

/-!
# A bond against two windows as a sum of lattice correlations

If the limit kernel has a definite sign near one triple of points, the
response of every bond near the first point has the same sign and a
common lower bound at small spacings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open Current.Lattice.Bound (IsLimit)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {G : Mixed} {b : Spacing} {f g : RealTest} {i : Fin 3}

/-- One current and two spins of different components. -/
def triple (i : Fin 3) (j k : Fin 2) : Fin 3 → Label := ![vector i, spin j, spin k]

/-- The antisymmetric part in the two components. -/
def skew (G : Mixed) (i : Fin 3) (v : Config 2 3) : ℝ :=
  G 3 (triple i 0 1) v - G 3 (triple i 1 0) v

/-- The same combination on the lattice. -/
def latticeSkew (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (i : Fin 3) (p : Fin 3 → Site) : ℝ :=
  latticeCorrelation ν (observable z) b (triple i 0 1) p -
    latticeCorrelation ν (observable z) b (triple i 1 0) p

/-- One bond in physical units against the pair of windows. -/
def single (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (b : Spacing) (f g : RealTest) (i : Fin 3) (p : Site) : ℝ :=
  ∫ σ, b.val⁻¹ ^ 2 * Current.bond betaChi i p σ * crossed f g (sampled z S b σ) ∂ν.toMeasure

theorem correlation_triple (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (i : Fin 3) (j k : Fin 2) (p x y : Site) :
    latticeCorrelation ν (observable z) b (triple i j k) ![p, x, y] =
      ∫ σ, b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
        (((z b).val * (σ x).val j) * ((z b).val * (σ y).val k)) ∂ν.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h₁ : observable z b (vector i) p σ = b.val⁻¹ ^ 2 * Current.bond betaChi i p σ := by
    simp [observable, vector, QFTInfra.CFT.axis, Pi.single_apply]
  have h₂ (j : Fin 2) (x : Site) : observable z b (spin j) x σ = (z b).val * (σ x).val j := by
    simp [observable, spin, spinValue, Pi.single_apply]
  change ∏ m, observable z b (triple i j k m) (![p, x, y] m) σ = _
  rw [Fin.prod_univ_three]
  change observable z b (vector i) p σ * observable z b (spin j) x σ *
    observable z b (spin k) y σ = _
  rw [h₁, h₂, h₂]
  ring

theorem sampled_component (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (i : Fin (2 : ℕ+)) (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    sampled z S b σ (componentTest i f) = ∑ x ∈ (location_finite hf b).toFinset,
      (b.val ^ 3 * f (location b x)) * ((z b).val * (σ x).val i) := by
  rw [sampled_sum hS z b i hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [componentTest_apply, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, mul_one]
  change _ * (b.val ^ 3 * (f (location b x) * _)) = _
  ring

theorem bond_continuous (i : Fin 3) (p : Site) : Continuous (Current.bond betaChi i p) :=
  StatisticalMechanics.Stiffness.Generator.continuous_current

/-- Expand both windows into their sites. -/
theorem single_expand (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (i : Fin 3) (p : Site) :
    single ν S z b f g i p = ∑ x ∈ (location_finite hf b).toFinset,
      ∑ y ∈ (location_finite hg b).toFinset, (b.val ^ 3 * f (location b x)) *
        (b.val ^ 3 * g (location b y)) * latticeSkew ν z b i ![p, x, y] := by
  have hc (j k : Fin 2) (x y : Site) : Continuous fun σ : SpinConfiguration 2 =>
      b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
        (((z b).val * (σ x).val j) * ((z b).val * (σ y).val k)) := by
    have hv (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
      have h : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
      exact continuous_subtypeVal.comp h
    have hs (j : Fin 2) (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hv x)
    exact (continuous_const.mul (bond_continuous i p)).mul
      ((continuous_const.mul (hs j x)).mul (continuous_const.mul (hs k y)))
  have hi (j k : Fin 2) (x y : Site) := (hc j k x y).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hd (x y : Site) : Integrable (fun σ : SpinConfiguration 2 =>
      b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
        (((z b).val * (σ x).val 0) * ((z b).val * (σ y).val 1)) -
      b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
        (((z b).val * (σ x).val 1) * ((z b).val * (σ y).val 0))) ν.toMeasure :=
    (hi 0 1 x y).sub (hi 1 0 x y)
  have he (σ : SpinConfiguration 2) :
      b.val⁻¹ ^ 2 * Current.bond betaChi i p σ * crossed f g (sampled z S b σ) =
      ∑ x ∈ (location_finite hf b).toFinset, ∑ y ∈ (location_finite hg b).toFinset,
        (b.val ^ 3 * f (location b x)) * (b.val ^ 3 * g (location b y)) *
          (b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
            (((z b).val * (σ x).val 0) * ((z b).val * (σ y).val 1)) -
          b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
            (((z b).val * (σ x).val 1) * ((z b).val * (σ y).val 0))) := by
    rw [crossed, sampled_component hS z b 0 hf, sampled_component hS z b 1 hf,
      sampled_component hS z b 0 hg, sampled_component hS z b 1 hg, Finset.sum_mul_sum,
      Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  unfold single
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (hd x y).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hd x y).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  refine congrArg (_ * ·) ((integral_sub (hi 0 1 x y) (hi 1 0 x y)).trans ?_)
  exact congrArg₂ (· - ·) (correlation_triple ν z b i 0 1 p x y).symm
    (correlation_triple ν z b i 1 0 p x y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
