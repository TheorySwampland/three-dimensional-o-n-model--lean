module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Family

/-! The integrated bound of the weighted tensors by the scalar moments of the
overlap, non-gaussianity/positive/polynomial.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

variable {P S α β : Type} [MeasurableSpace P] [MeasurableSpace S] [Fintype α] [Fintype β]

namespace Data

variable (X : Data P S α β) (π : Measure P) [IsProbabilityMeasure π] (κ : Kernel P S)
  [IsMarkovKernel κ]

/-- The square of the mean tensor with a truncated exponential weight. -/
def weighted (M : ℕ) (t : ℝ) (c : ℕ) (p : P) : ℝ :=
  tensor (κ p) (X.U p) (X.F p) (fun s => partialExp M (t * side (κ p) (X.U p) (X.H p) s)) c

theorem weighted_bounded (M : ℕ) (t : ℝ) (c : ℕ) : Bounded (X.weighted κ M t c) :=
  X.tensor_joint κ (partialExp_bounded (X.side_joint κ) M t) c

omit [Fintype β] in
theorem integral_overlap_pow_le {r : ℝ} (hr : 0 < r) {M b : ℕ} (hb : b ≤ 4 * M)
    (h : ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (8 * M) ∂(κ p).prod (κ p) ∂π ≤ r ^ (8 * M)) :
    ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (2 * b) ∂(κ p).prod (κ p) ∂π ≤ 2 * r ^ (2 * b) := by
  have e (n : ℕ) : ∫ p, ∫ z, |overlap (X.U p) (X.H p) z| ^ (2 * n) ∂(κ ×ₖ κ) p ∂π =
      ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (2 * n) ∂(κ p).prod (κ p) ∂π := by
    simp_rw [(even_two_mul n).pow_abs, Kernel.prod_apply]
  rw [← e]
  refine integral_pow_le_of_pow π (κ ×ₖ κ) X.overlap_joint.abs (fun _ => abs_nonneg _) hr
    (show 2 * b ≤ 2 * (4 * M) by omega) ?_
  rw [e, show 2 * (4 * M) = 8 * M by ring]
  exact h

/-- The integrated weighted bound. `G` bounds the mixed moments, `f` is the
fourth moment norm of the second vector. -/
theorem integral_weighted_le {M c : ℕ} (hM : Even M) (hc : c ≤ M) {t r f G : ℝ} (ht : 0 ≤ t)
    (hr : 0 < r) (hf : 0 < f)
    (h2 : ∫ p, ∫ s, (∑ k, X.F p s k ^ 2) ^ 2 ∂κ p ∂π ≤ f ^ 4)
    (h3 : ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (8 * M) ∂(κ p).prod (κ p) ∂π ≤ r ^ (8 * M))
    (h4 : ∀ b ≤ M, |∫ p, ∫ z, pair (X.F p) z * overlap (X.U p) (X.H p) z ^ b
      ∂(κ p).prod (κ p) ∂π| ≤ G * r ^ b) :
    ∫ p, partialExp M (t * center (κ p) (X.U p) (X.H p)) *
        (t ^ c / c.factorial * X.weighted κ M t c p) ∂π ≤
      G * partialExp M (t * r) +
        3 / 2 * f ^ 2 * ∑ b ∈ Ico (M + 1) (4 * M + 1), (11 * (t * r)) ^ b / b.factorial := by
  let A : ℕ → P → ℝ := fun b p => ∫ z, pair (X.F p) z * overlap (X.U p) (X.H p) z ^ b
    ∂(κ p).prod (κ p)
  let B : P → ℝ := fun p => ∫ s, (∑ k, X.F p s k ^ 2) ^ 2 ∂κ p
  let E : ℕ → P → ℝ := fun b p => ∫ z, overlap (X.U p) (X.H p) z ^ (2 * b) ∂(κ p).prod (κ p)
  let l : ℕ → ℝ := fun b => (11 * r) ^ b / f ^ 2
  have l0 (b) : 0 < l b := by positivity
  have hA (b) : Bounded (A b) := (X.pair_joint.mul (X.overlap_joint.pow b)).double κ
  have hB : Bounded B := ((Bounded.sum _ fun k => (X.hF k).pow 2).pow 2).kernel κ
  have hE (b) : Bounded (E b) := (X.overlap_joint.pow (2 * b)).double κ
  have point (p : P) : partialExp M (t * center (κ p) (X.U p) (X.H p)) *
      (t ^ c / c.factorial * X.weighted κ M t c p) ≤
      ∑ b ∈ range (M + 1), t ^ b / b.factorial * A b p +
        ∑ b ∈ Ico (M + 1) (4 * M + 1), t ^ b / b.factorial *
          ((l b * B p + (l b)⁻¹ * (11 ^ (2 * b) * E b p)) / 2) := by
    have hu := X.sliceU p
    have hF := X.sliceF p
    have hh := X.sliceH p
    refine (partialExp_mul_tensor_le (κ p) hu hF hh hM hc ht).trans (add_le_add (le_of_eq ?_) ?_)
    · have e (z : S × S) : pair (X.F p) z * partialExp M (t * overlap (X.U p) (X.H p) z) =
          ∑ b ∈ range (M + 1), t ^ b / b.factorial *
            (pair (X.F p) z * overlap (X.U p) (X.H p) z ^ b) := by
        rw [partialExp, mul_sum]
        exact sum_congr rfl fun b _ => by rw [mul_pow]; ring
      simp_rw [e]
      rw [integral_finsetSum _ fun b _ => (((pair_bounded hF).mul
        ((overlap_bounded hu hh).pow b)).const_mul _).integrable _]
      exact sum_congr rfl fun b _ => integral_const_mul _ _
    · have e (z : S × S) : |pair (X.F p) z| * ∑ b ∈ Ico (M + 1) (4 * M + 1),
          (t * size (κ p) (X.U p) (X.H p) z) ^ b / (b.factorial : ℝ) =
          ∑ b ∈ Ico (M + 1) (4 * M + 1), t ^ b / b.factorial *
            (|pair (X.F p) z| * size (κ p) (X.U p) (X.H p) z ^ b) := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by rw [mul_pow]; ring
      simp_rw [e]
      rw [integral_finsetSum _ fun b _ => (((pair_bounded hF).abs.mul
        ((size_bounded (κ p) hu hh).pow b)).const_mul _).integrable _]
      refine sum_le_sum fun b _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_pair_size_le (κ p) hu hF hh b (l0 b))
        (by positivity)
  have hL : Bounded fun p => partialExp M (t * center (κ p) (X.U p) (X.H p)) *
      (t ^ c / c.factorial * X.weighted κ M t c p) :=
    (partialExp_bounded (X.center_joint κ) M t).mul ((X.weighted_bounded κ M t c).const_mul _)
  have h1 (b) := (hA b).const_mul (t ^ b / b.factorial)
  have h5 (b) := ((((hB.const_mul (l b)).add (((hE b).const_mul (11 ^ (2 * b))).const_mul
    (l b)⁻¹)).div_const 2).const_mul (t ^ b / b.factorial))
  refine (integral_mono (hL.integrable _) (((Bounded.sum _ h1).add
    (Bounded.sum _ h5)).integrable _) point).trans ?_
  rw [integral_add ((Bounded.sum _ h1).integrable _) ((Bounded.sum _ h5).integrable _),
    integral_finsetSum _ fun b _ => (h1 b).integrable _,
    integral_finsetSum _ fun b _ => (h5 b).integrable _]
  refine add_le_add ?_ ?_
  · rw [partialExp, mul_sum]
    refine sum_le_sum fun b hb => ?_
    rw [integral_const_mul, mul_pow]
    have := (le_abs_self _).trans (h4 b (Nat.lt_succ_iff.1 (mem_range.1 hb)))
    calc _ ≤ t ^ b / b.factorial * (G * r ^ b) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    have hb' : b ≤ 4 * M := by have := (mem_Ico.1 hb).2; omega
    have e2 : ∫ p, E b p ∂π ≤ 2 * r ^ (2 * b) := X.integral_overlap_pow_le π κ hr hb' h3
    rw [integral_const_mul, integral_div, integral_add ((hB.const_mul _).integrable _)
      ((((hE b).const_mul _).const_mul _).integrable _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    calc _ ≤ t ^ b / b.factorial * ((l b * f ^ 4 + (l b)⁻¹ * (11 ^ (2 * b) * (2 * r ^ (2 * b)))) / 2) := by
          gcongr
      _ = _ := by
          simp only [l]
          rw [mul_pow, mul_pow 11 (t * r), mul_pow t r, pow_mul, pow_mul,
            show ((11:ℝ) ^ 2) ^ b = 11 ^ b * 11 ^ b by rw [sq, mul_pow],
            show (r ^ 2) ^ b = r ^ b * r ^ b by rw [sq, mul_pow]]
          field_simp
          ring

end Data

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
