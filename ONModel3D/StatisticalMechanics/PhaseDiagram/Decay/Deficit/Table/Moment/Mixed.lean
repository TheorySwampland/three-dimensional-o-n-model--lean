module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bound

/-! The conditional mixed tensor from the scalar moments of a corrected overlap,
non-gaussianity/positive/polynomial.md (1), (2). The bound holds from `j = 4` on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

namespace Data

/-- The square of the bound of polynomial.md (2) in explicit constants. -/
theorem integral_moment_le {P S α β : Type} [MeasurableSpace P] [MeasurableSpace S] [Fintype α]
    [Fintype β] (X : Data P S α β) (π : Measure P) [IsProbabilityMeasure π] (κ : Kernel P S)
    [IsMarkovKernel κ] {A J B x : ℝ} (hA : 1 ≤ A) (hJ : 4 ≤ J) (hB : 1 ≤ B) (hx : 0 ≤ x) {M c : ℕ}
    (hM : Even M) (hM1 : 2000 * (A + 1) * J ≤ M) (hc : (c:ℝ) ≤ J)
    (h1 : ∫ p, ∫ s, (∑ a, X.U p s a ^ 2) ^ (8 * M) ∂κ p ∂π ≤ (J ^ A) ^ (16 * M))
    (h2 : ∫ p, ∫ s, (∑ k, X.F p s k ^ 2) ^ 2 ∂κ p ∂π ≤ (B * J ^ (A * J)) ^ 4)
    (h3 : ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (8 * M) ∂(κ p).prod (κ p) ∂π ≤
      (J ^ (0.53:ℝ)) ^ (8 * M))
    (h4 : ∀ b ≤ M, |∫ p, ∫ z, pair (X.F p) z * overlap (X.U p) (X.H p) z ^ b
      ∂(κ p).prod (κ p) ∂π| ≤ B ^ 2 * J ^ x * (J ^ (0.53:ℝ)) ^ b) :
    ∫ p, X.moment κ c p ∂π ≤ 4 * 144 ^ M * Real.exp (4 * J) * B ^ 2 * J ^ (x + 0.56 * c) := by
  have J0 : 0 < J := by linarith
  have J1 : 1 ≤ J := by linarith
  have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have hcM' : (c:ℝ) ≤ M := by nlinarith
  have hcM : c ≤ M := by exact_mod_cast hcM'
  have M1 : 1 ≤ M := by
    have : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM1
    exact_mod_cast this
  set g : ℝ := J ^ (0.55:ℝ)
  set T : ℝ := J ^ (0.44:ℝ) with hT
  have T0 : 0 < T := by positivity
  set K : ℝ := 2 * B ^ 2 * J ^ x * Real.exp (2 * J) with hK
  have h1' : ∫ p, ∫ s, (∑ a, X.U p s a ^ 2) ^ (8 * M) ∂κ p ∂π ≤ (J ^ (2 * A)) ^ (8 * M) := by
    refine h1.trans (le_of_eq ?_)
    rw [mul_comm 2 A, Real.rpow_mul J0.le, Real.rpow_two, ← pow_mul]
    congr 1; ring
  have low : Real.exp (2 * T * g) * (c.factorial / T ^ c) * K ≤
      Real.exp (2 * J) * J ^ (0.56 * (c:ℝ)) * K := by
    have e1 : 2 * T * g ≤ 2 * J := by
      have : T * g ≤ J := by
        rw [hT, ← Real.rpow_add J0]; nth_rw 2 [← Real.rpow_one J]
        exact Real.rpow_le_rpow_of_exponent_le J1 (by norm_num)
      linarith
    have e2 : c.factorial / T ^ c ≤ J ^ (0.56 * (c:ℝ)) := by
      rw [div_le_iff₀ (by positivity), hT, ← Real.rpow_natCast (J ^ (0.44:ℝ)),
        ← Real.rpow_mul J0.le, ← Real.rpow_add J0]
      calc (c.factorial : ℝ) ≤ (c:ℝ) ^ c := by exact_mod_cast Nat.factorial_le_pow c
        _ ≤ J ^ c := by gcongr
        _ = _ := by rw [← Real.rpow_natCast]; congr 1; ring
    have := Real.exp_le_exp.2 e1
    gcongr
  have calm_ := X.integral_calm_moment_le π κ (c := c) (g := g) M1 T0
    (K := Real.exp (2 * J) * J ^ (0.56 * (c:ℝ)) * K) (by positivity) fun t ht1 ht2 =>
      (X.integral_calm_weighted_le π κ hM T0 ht1 ht2 (by positivity)
        ((X.integral_weighted_le π κ hM hcM (T0.le.trans ht1) (by positivity) (by positivity)
          h2 h3 h4).trans (mixed_le hA hJ hB hx hM1 (T0.le.trans ht1) ht2))).trans low
  have wild := (X.integral_wild_moment_le π κ hcM (m := J ^ (-(4 * A * J)) / B ^ 2)
    (n := J ^ (-((12 * A + 4) * J))) (g := g) (by positivity) (by positivity) (by positivity)
    (by positivity) h1' h2 h3).trans (wild_le hA hJ hB hM1 hc)
  have hb := X.moment_bounded κ c
  have split : ∫ p, X.moment κ c p ∂π = ∫ p, (X.calm κ g).indicator (X.moment κ c) p ∂π +
      ∫ p, (X.calm κ g)ᶜ.indicator (X.moment κ c) p ∂π := by
    rw [← integral_add ((hb.indicator (X.calm_measurable κ g)).integrable _)
      ((hb.indicator (X.calm_measurable κ g).compl).integrable _)]
    exact integral_congr_ae (ae_of_all _ fun p =>
      (congrFun (Set.indicator_self_add_compl (X.calm κ g) (X.moment κ c)) p).symm)
  have one : 1 ≤ 144 ^ M * Real.exp (4 * J) * J ^ (x + 0.56 * c) := by
    have a1 : (1:ℝ) ≤ 144 ^ M := one_le_pow₀ (by norm_num)
    have a2 : 1 ≤ Real.exp (4 * J) := Real.one_le_exp (by positivity)
    have a3 : 1 ≤ J ^ (x + 0.56 * c) := Real.one_le_rpow J1 (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
  have e : 144 ^ M * (Real.exp (2 * J) * J ^ (0.56 * (c:ℝ)) * K) =
      2 * B ^ 2 * (144 ^ M * Real.exp (4 * J) * J ^ (x + 0.56 * c)) := by
    rw [hK, Real.rpow_add J0, show 4 * J = 2 * J + 2 * J by ring, Real.exp_add]; ring
  rw [split]
  rw [e] at calm_
  nlinarith [mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ 2 * B ^ 2)]

end Data

/-- non-gaussianity/positive/polynomial.md (2). The two samples are independent
with the law `κ p` for a given `p`, `X.moment κ c p` is the square of the
Hilbert--Schmidt norm of the conditional mean of `(U - E U) ^ ⊗ c ⊗ F`. -/
theorem polynomial_moment {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 4 ≤ j →
    ∀ M : ℕ, Even M → 2000 * (A + 1) * j ≤ M → (M:ℝ) ≤ 2000 * (A + 1) * j + 2 →
    ∀ (P S α β : Type) [MeasurableSpace P] [MeasurableSpace S] [Fintype α] [Fintype β]
      (X : Data P S α β) (π : Measure P) [IsProbabilityMeasure π] (κ : Kernel P S)
      [IsMarkovKernel κ] (B : ℝ) (f : ℕ), 1 ≤ B →
      ∫ p, ∫ s, (∑ a, X.U p s a ^ 2) ^ (8 * M) ∂κ p ∂π ≤ ((j:ℝ) ^ A) ^ (16 * M) →
      ∫ p, ∫ s, (∑ k, X.F p s k ^ 2) ^ 2 ∂κ p ∂π ≤ (B * (j:ℝ) ^ (A * j)) ^ 4 →
      ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (8 * M) ∂(κ p).prod (κ p) ∂π ≤
        ((j:ℝ) ^ (0.53:ℝ)) ^ (8 * M) →
      (∀ b ≤ M, |∫ p, ∫ z, pair (X.F p) z * overlap (X.U p) (X.H p) z ^ b
        ∂(κ p).prod (κ p) ∂π| ≤ B ^ 2 * (j:ℝ) ^ (0.53 * ((f:ℝ) + b))) →
      ∀ c ≤ j, Real.sqrt (∫ p, X.moment κ c p ∂π) ≤
        C ^ j * B * (j:ℝ) ^ (0.28 * (c:ℝ) + 0.265 * f) := by
  refine ⟨2 * Real.exp 2 * 12 ^ (2002 * (A + 1)), by positivity, ?_⟩
  intro j hj M hM hM1 hM2 P S α β _ _ _ _ X π _ κ _ B f hB h1 h2 h3 h4 c hc
  have hJ : (4:ℝ) ≤ j := by exact_mod_cast hj
  have J0 : (0:ℝ) < j := by linarith
  have key := X.integral_moment_le π κ hA hJ hB (x := 0.53 * f) (by positivity) hM hM1
    (by exact_mod_cast hc) h1 h2 h3 fun b hb => (h4 b hb).trans (le_of_eq (by
      rw [← Real.rpow_natCast ((j:ℝ) ^ (0.53:ℝ)) b, ← Real.rpow_mul J0.le, mul_assoc,
        ← Real.rpow_add J0]
      ring_nf))
  refine Real.sqrt_le_iff.2 ⟨by positivity, key.trans ?_⟩
  have a1 : (4:ℝ) ≤ (2 ^ j) ^ 2 := by
    calc (4:ℝ) = (2 ^ 1) ^ 2 := by norm_num
      _ ≤ (2 ^ j) ^ 2 := by gcongr <;> [norm_num; omega]
  have a2 : (144:ℝ) ^ M ≤ (((12:ℝ) ^ (2002 * (A + 1))) ^ j) ^ 2 := by
    rw [show (144:ℝ) = 12 ^ 2 by norm_num, ← pow_mul, mul_comm 2 M, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have a3 : Real.exp (4 * j) = (Real.exp 2 ^ j) ^ 2 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have a4 : (j:ℝ) ^ (0.53 * (f:ℝ) + 0.56 * c) = ((j:ℝ) ^ (0.28 * (c:ℝ) + 0.265 * f)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul J0.le]; congr 1; push_cast; ring
  rw [a3, a4]
  calc _ ≤ (2 ^ j) ^ 2 * (((12:ℝ) ^ (2002 * (A + 1))) ^ j) ^ 2 * (Real.exp 2 ^ j) ^ 2 * B ^ 2 *
        ((j:ℝ) ^ (0.28 * (c:ℝ) + 0.265 * f)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
