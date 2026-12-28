module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Representation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
public import Mathlib.Algebra.Order.Chebyshev

/-! # Uniform prediction and second moment bounds for a bounded family of polynomials -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction NonGaussian MeasureTheory Filter
open Construction.Displacement.Report (Window SingleBox wall)

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {m n r : ℕ}

variable {ρ : ProbabilityMeasure (SpinConfiguration 2)} {d : ℕ}

def wordCost (d : ℕ) (C : ℝ) : ℝ := 1 + d * momentCost d C

theorem wordCost_nonneg (d : ℕ) (C : ℝ) : 0 ≤ wordCost d C :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (momentCost_nonneg _ _))

theorem mono_square (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 < C)
    (hρ : ρ = ν ∨ ρ = freeCube (64*r)) {P : Monomial r} (hp : P.Bound ν d C) :
    (∫ σ, |P.eval σ|^2 ∂ρ.toMeasure) ≤ wordCost d C := by
  let F := fun i => Signal.field (box (18*r)) (P.weight i) (P.color i)
  have hi (i) : Integrable (fun σ => (F i σ)^(2*d)) ρ.toMeasure :=
    ((Signal.continuous_field _ _ _).pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hx : IsBoundedObservable P.eval :=
    .of_continuous (continuous_finsetProd _ fun _ _ => Signal.continuous_field _ _ _)
  refine (integral_mono ((Displacement.Odd.bounded_pow hx 2).integrable ρ)
    ((integrable_const 1).add hj) (fun σ => product_square hp.degree (fun i => F i σ))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hi i)]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => field_moment hν hr hC hρ hp i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.degree) (momentCost_nonneg _ _)

def polyCost (d : ℕ) (C : ℝ) : ℝ := d * (d * (C^2 * wordCost d C))

theorem polyCost_nonneg (d : ℕ) (C : ℝ) : 0 ≤ polyCost d C :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sq_nonneg _) (wordCost_nonneg _ _)))

theorem poly_square (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hC : 0 < C)
    (hρ : ρ = ν ∨ ρ = freeCube (64*r)) {P : Poly r} (hp : P.Bound ν d C) :
    (∫ σ, |P.eval σ|^2 ∂ρ.toMeasure) ≤ polyCost d C := by
  let F := fun i σ => P.coeff i ^ 2 * |(P.term i).eval σ|^2
  have hi (i) : Integrable (F i) ρ.toMeasure := by
    have hx : IsBoundedObservable (P.term i).eval :=
      .of_continuous (continuous_finsetProd _ fun _ _ => Signal.continuous_field _ _ _)
    exact ((Displacement.Odd.bounded_pow hx 2).integrable ρ).const_mul _
  have hh (i) : (∫ σ, F i σ ∂ρ.toMeasure) ≤ C^2 * wordCost d C := by
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp.coeff i) 2)
      (mono_square hν hr hC hρ (hp.term i)) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have hj := integrable_finsetSum Finset.univ fun i _ => hi i
  have ht (σ) : |P.eval σ| ^ 2 ≤ (P.size:ℝ) * ∑ i, F i σ := by
    simpa only [Poly.eval, F, sq_abs, mul_pow, Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => P.coeff i * (P.term i).eval σ)
  refine (integral_mono ((Displacement.Odd.bounded_pow (bounded P) 2).integrable ρ)
    (hj.const_mul (P.size : ℝ)) ht).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hh i)) (Nat.cast_nonneg P.size)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (P.size : ℝ) ≤ d := Nat.cast_le.mpr hp.size
  have hu := mul_nonneg (sq_nonneg C) (wordCost_nonneg d C)
  exact mul_le_mul hs (mul_le_mul_of_nonneg_right hs hu)
    (mul_nonneg (Nat.cast_nonneg _) hu) (Nat.cast_nonneg _)

end Approximation

open Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem poly_bound (hν : IsFreeBoundaryState betaChi ν) (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, 0 < r → ∀ P : Poly r, P.Bound ν d C →
      (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) ≤ B ∧ prediction P.eval (64*r) ≤ B := by
  have hB := polyCost_nonneg d C
  refine ⟨1 + polyCost d C, by positivity, fun r hr P hp => ⟨?_, ?_⟩⟩
  · exact (poly_square hν hr hC (.inl rfl) hp).trans (le_add_of_nonneg_left zero_le_one)
  · have hb := bounded P
    let ρ := freeCube (64*r)
    refine (prediction_le_integral (by omega : 0 < 64*r) hb.1 (hb.integrable ρ)).trans ?_
    have he := (Mesh.Grid.sq_average_le (hb.integrable ρ).abs
      ((Displacement.Odd.bounded_pow hb 2).integrable ρ)).trans (poly_square hν hr hC (.inr rfl) hp)
    exact le_of_sq_le_sq (he.trans (by nlinarith [sq_nonneg (polyCost d C)])) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
