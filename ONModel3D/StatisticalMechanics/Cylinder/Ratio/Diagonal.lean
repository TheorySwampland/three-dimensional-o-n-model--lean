module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Exponent
import Mathlib.Tactic

/-! Exact finite-dimensional Gaussian density-ratio moments after the orthogonal change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {s t u v : ℝ}

variable {I : Type} [Fintype I]

def vector (s : ℝ) (x : I → ℝ) : ℝ := ∏ i, relative s (x i)

theorem diagonal (hu : u ∈ Set.Ioo (0 : ℝ) 1) (p : Mehler.Pair I) :
    U u p.1 p.2 ^ 2 =
      vector (spread u) (axes p).1 * vector (spread u)⁻¹ (axes p).2 := by
  rw [Mehler.square hu p, joint, ← sq, ← sq, trace, div_inv_eq_mul,
    ← Finset.card_univ, ← prod_const, D, Mehler.pdf, Mehler.pdf,
    ← prod_div_distrib, ← prod_pow, ← prod_mul_distrib,
    vector, vector, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  exact diagonal_entry hu (p.1 i) (p.2 i)

def axisRatio (s t : ℝ) (x : I → ℝ) : ℝ := vector s x ^ 2 / vector t x

theorem integral_axisRatio (I : Type) [Fintype I] (hs : 0 < s) (ht : 0 < t) (h : s / t < 2) :
    (∫ x, axisRatio s t x ∂ν I) = cost (s / t) ^ Fintype.card I := by
  simp only [axisRatio, vector, ← prod_pow, ← prod_div_distrib]
  rw [integral_fintype_prod_eq_prod (fun _ : I =>
    fun y => relative s y ^ 2 / relative t y)]
  simp only [integral_relative hs ht h, prod_const, card_univ]

theorem ratio_diagonal (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (p : Mehler.Pair I) :
    U u p.1 p.2 ^ 4 / U v p.1 p.2 ^ 2 =
      axisRatio (spread u) (spread v) (axes p).1 *
        axisRatio (spread u)⁻¹ (spread v)⁻¹ (axes p).2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, diagonal hu p, diagonal hv p, mul_pow, mul_div_mul_comm]
  rfl

theorem integral_pair (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hp : spread u / spread v < 2)
    (hm : spread v / spread u < 2) :
    (∫ p, U u p.1 p.2 ^ 4 / U v p.1 p.2 ^ 2 ∂(ν I).prod (ν I)) =
      (cost (spread u / spread v) * cost (spread v / spread u)) ^ Fintype.card I := by
  have hi : (spread u)⁻¹ / (spread v)⁻¹ < 2 := by rwa [inv_div_inv]
  have h := (axes_preserving I).integral_comp (axes_embedding I)
    (fun p => axisRatio (spread u) (spread v) p.1 * axisRatio (spread u)⁻¹ (spread v)⁻¹ p.2)
  simp only [ratio_diagonal hu hv]
  rw [h, integral_prod_mul (axisRatio _ _) (axisRatio _ _),
    integral_axisRatio I (spread_pos hu) (spread_pos hv) hp,
    integral_axisRatio I (inv_pos.mpr (spread_pos hu)) (inv_pos.mpr (spread_pos hv)) hi,
    inv_div_inv, mul_pow]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
