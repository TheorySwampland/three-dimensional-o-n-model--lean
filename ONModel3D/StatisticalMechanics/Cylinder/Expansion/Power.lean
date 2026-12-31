module

public import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Symbol
import Mathlib.Tactic

/-! Fourier power per site equals the real part of the transform
of the uncentered two-point function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (fieldLaw)
open Stiffness.Slab (torusKernel kernel_eq_fieldLaw kernel_shift)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (Prism transform character character_add character_neg sum_difference)
open scoped ComplexConjugate

variable {N : ℕ+} {n m : ℕ} [NeZero n] [NeZero m]

theorem power (f : Prism n m → ℝ) (k : Prism n m) :
    Complex.normSq (transform f k) =
      ∑ x, ∑ y, f x * f y * (character k (y-x)).re := by
  have he : conj (transform f k) * transform f k =
      ∑ x, ∑ y, ((f x * f y : ℝ) : ℂ) * character k (y-x) := by
    rw [transform, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, character_add, character_neg,
      Complex.ofReal_mul]
    ring
  rw [mul_comm, Complex.mul_conj] at he
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using
    congrArg Complex.re he

theorem mean_power (j : Fin N) (β h : ℝ) (k : Prism n m) :
    (∫ σ, Complex.normSq (transform (fun x => (σ x).val j) k)
      ∂(fieldLaw β (prismMap n m) (0 : Fin N) h).toMeasure) =
        (Fintype.card (Prism n m) : ℝ) *
          (transform (torusKernel 0 j β h (prismMap n m)) k).re := by
  let μ := (fieldLaw β (prismMap n m) (0 : Fin N) h).toMeasure
  let K := torusKernel 0 j β h (prismMap n m)
  let f (x y : Prism n m) (σ : PeriodicConfig N (Prism n m)) :=
    (σ x).val j * (σ y).val j * (character k (y-x)).re
  have hi (x y) (_ : y ∈ Finset.univ) : Integrable (f x y) μ :=
    (((ExternalField.Decay.continuous_coord x j).mul
      (ExternalField.Decay.continuous_coord y j)).mul_const _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj (x) (_ : x ∈ Finset.univ) : Integrable (fun σ => ∑ y, f x y σ) μ :=
    integrable_finsetSum _ (hi x)
  simp_rw [power]
  rw [integral_finsetSum _ hj]
  refine Eq.trans ?_ ((sum_difference (fun z => K z * (character k z).re)).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (hi x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [f, μ, K]
    rw [integral_mul_const, ← kernel_eq_fieldLaw, kernel_shift]
  simp only [transform, Complex.re_sum, Complex.re_ofReal_mul, K]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion
