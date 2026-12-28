module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedIntegral
public import Mathlib.Algebra.Order.Chebyshev

/-! Local square integrability of the ordered majorant in the strict magnetic range.
The square of each row costs one factor depending only on the magnetic order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion

private theorem row_sq {n : ℕ} (s : Finset (Fin n)) (u : ℝ) (w : Fin n → ℝ) :
    (1 + u + ∑ i ∈ s, w i)^2 ≤
      (2*(n:ℝ)+4) * (1 + u^2 + ∑ i ∈ s, (w i)^2) := by
  have hcount : (s.card : ℝ) ≤ n := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))
  have hsum : 0 ≤ ∑ i ∈ s, (w i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := (sq_sum_le_card_mul_sum_sq (s := s) (f := w)).trans
    (mul_le_mul_of_nonneg_right hcount hsum)
  have ha : (1 + u)^2 ≤ 2 * (1 + u^2) := by nlinarith [sq_nonneg (1-u)]
  calc
    _ ≤ 2 * ((1+u)^2 + (∑ i ∈ s, w i)^2) := by
      nlinarith only [sq_nonneg (1+u-∑ i ∈ s, w i)]
    _ ≤ _ := by
      nlinarith only [ha, hs, hsum, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (show 0 ≤ 1+u^2 from by positivity)]

theorem orderedWeight_sq_le (Δ : ℝ) (x : Point 2) {n : ℕ} (y : Config 2 n) :
    orderedWeight Δ x y ^ 2 ≤ (2*(n:ℝ)+4)^n * orderedWeight (2*Δ) x y := by
  have hs (u : Point 2) (a : ℝ) : (radius u ^ a)^2 = radius u ^ (a*2) := by
    simpa only [Nat.cast_ofNat] using
      (Real.rpow_mul_natCast (show 0 ≤ radius u from Real.sqrt_nonneg _) a 2).symm
  have he (u : Point 2) : (radius u ^ (-Δ))^2 = radius u ^ (-(2*Δ)) := by
    rw [hs, show -Δ * 2 = -(2*Δ) by ring]
  have hp (u : Point 2) : (radius u ^ (-2*Δ))^2 = radius u ^ (-2*(2*Δ)) := by
    rw [hs, show -2*Δ * 2 = -2*(2*Δ) by ring]
  unfold orderedWeight
  rw [← Finset.prod_pow, ← Fin.prod_const n (2*(n:ℝ)+4), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  simpa only [he, hp] using row_sq (Finset.univ.filter (i < ·))
    (radius (y i - x) ^ (-Δ)) (fun j => radius (y i - y j) ^ (-2*Δ))

theorem orderedWeight_sq_integrableOn {Δ : ℝ} (hΔ : 0 < Δ) (hu : Δ < 3/4)
    {n : ℕ} {K : Set (Point 2 × Config 2 n)} (hK : IsCompact K) :
    IntegrableOn (fun p : Point 2 × Config 2 n => orderedWeight Δ p.1 p.2 ^ 2) K := by
  have hi := orderedWeight_integrableOn (Δ := 2*Δ) (by linarith) (by linarith) hK
  refine (hi.const_mul ((2*(n:ℝ)+4)^n)).mono'
    ((orderedWeight_measurable Δ n).pow_const (2:ℕ)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact orderedWeight_sq_le Δ _ _

theorem orderedWeight_sq_magnetic {Δ : ℝ} (hΔ : 0 < Δ) (hu : Δ < 3/4)
    {n : ℕ} {K : Set (Config 2 n)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Point 2, IntegrableOn (fun y => orderedWeight Δ x y ^ 2) K ∧
      (∫ y in K, orderedWeight Δ x y ^ 2) ≤ C := by
  obtain ⟨C, hC, hc⟩ := orderedWeight_magnetic (Δ := 2*Δ) (by linarith) (by linarith) hK
  let D := (2*(n:ℝ)+4)^n
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*C, mul_pos hD hC, fun x => ?_⟩
  have hi : IntegrableOn (fun y => orderedWeight Δ x y ^ 2) K := by
    refine ((hc x).1.const_mul D).mono'
      ((orderedWeight_fixed Δ x n).pow_const (2:ℕ)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact orderedWeight_sq_le Δ x y
  refine ⟨hi, (integral_mono hi ((hc x).1.const_mul D) (orderedWeight_sq_le Δ x)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hc x).2 hD.le

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
