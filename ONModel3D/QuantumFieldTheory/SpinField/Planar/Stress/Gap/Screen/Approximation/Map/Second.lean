module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Algebra

/-! # Comparing a transported table through its concatenated rows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {f : ℕ → Site → Site} {w : ℕ → Site → ℝ} {A d r m : ℕ}
    {C δ ε : ℝ}

theorem Poly.integral_mapEval_sq (P : Poly r) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : Site → Site) (u : Site → ℝ) :
    (∫ σ, |P.mapEval F u σ|^2 ∂ν.toMeasure) =
      ∑ i, ∑ j, P.coeff i * P.coeff j *
        ∫ σ, ((P.term i).pair (P.term j)).mapEval F u σ ∂ν.toMeasure := by
  let g (i j : Fin P.size) (σ : SpinConfiguration 2) :=
    P.coeff i * P.coeff j * ((P.term i).pair (P.term j)).mapEval F u σ
  have hi (i j) : Integrable (g i j) ν.toMeasure :=
    ((((P.term i).pair (P.term j)).continuous_mapEval F u).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have he (σ) : |P.mapEval F u σ|^2 = ∑ i, ∑ j, g i j σ := by
    rw [sq_abs, sq, mapEval, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold g
    rw [Monomial.pair_mapEval, mul_mul_mul_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [g, integral_const_mul]

namespace Approximation

def price (d : ℕ) (C : ℝ) : ℝ := ((d:ℝ)+1)^2 * C^2

theorem price_pos (d : ℕ) (hC : 0 < C) : 0 < price d C := by
  unfold price
  positivity

theorem compare_square (ν : ProbabilityMeasure (SpinConfiguration 2)) {F : Site → Site}
    {u : Site → ℝ} (hε : 0 < ε) (P : Poly r) (hp : P.Bound ν d C)
    (h : ∀ Q : Monomial r, Q.Bound ν (d+d) C →
      |(∫ σ, Q.mapEval F u σ ∂ν.toMeasure) - (∫ σ, Q.eval σ ∂ν.toMeasure)| ≤ ε) :
    |(∫ σ, |P.mapEval F u σ|^2 ∂ν.toMeasure) - (∫ σ, |P.eval σ|^2 ∂ν.toMeasure)| ≤
      price d C * ε := by
  rw [← P.mapEval_id, P.integral_mapEval_sq, P.integral_mapEval_sq, ← Finset.sum_sub_distrib]
  have hh (i j : Fin P.size) :
      |P.coeff i * P.coeff j *
        ((∫ σ, ((P.term i).pair (P.term j)).mapEval F u σ ∂ν.toMeasure) -
          (∫ σ, ((P.term i).pair (P.term j)).eval σ ∂ν.toMeasure))| ≤ C^2 * ε := by
    rw [abs_mul, abs_mul, sq]
    have hc := (abs_nonneg _).trans (hp.coeff i)
    exact mul_le_mul (mul_le_mul (hp.coeff i) (hp.coeff j) (abs_nonneg _) hc)
      (h _ (Monomial.pair_bound (hp.term i) (hp.term j))) (abs_nonneg _) (mul_nonneg hc hc)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [← Finset.sum_sub_distrib, ← mul_sub, Monomial.mapEval_id]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh i j)))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (P.size : ℝ) ≤ d + 1 :=
    (Nat.cast_le.mpr hp.size).trans (le_add_of_nonneg_right zero_le_one)
  rw [← mul_assoc, ← sq, price, mul_assoc (((d:ℝ)+1)^2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) (by positivity)

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
