module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Energy

/-! The weak derivative against one test is bounded by the total energy
and the reciprocal-conductance norm of that test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A q : ι → (ι → ℝ) → ℝ}
  {a u χ φ : (ι → ℝ) → ℝ}

theorem test_bound (ha : Continuous a) (hp : ∀ x, 0 < a x)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (hφ : ContDiff ℝ 1 φ)
    (hl : HasCompactSupport φ) (i : ι) :
    (∫ x, u x * D i φ x)^2 ≤ (∫ x, a x * (D i u x)^2) * ∫ x, φ x^2 / a x := by
  have hs (x) := Real.sqrt_pos.mpr (hp x)
  have hf : MemLp (fun x => √(a x) * D i u x) 2 :=
    (ha.sqrt.mul (continuous_D hu i)).memLp_of_hasCompactSupport (compact_D hk i).mul_left
  have hg : MemLp (fun x => φ x / √(a x)) 2 := by
    simp only [div_eq_mul_inv]
    exact (hφ.continuous.mul (ha.sqrt.inv₀ fun x => (hs x).ne')).memLp_of_hasCompactSupport
      hl.mul_right
  have he (x) : √(a x) * D i u x * (φ x / √(a x)) = D i u x * φ x := by
    rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ (hs x).ne']
  rw [ibp hu hφ hl i, neg_sq]
  simpa only [he, mul_pow, div_pow, Real.sq_sqrt (hp _).le] using sq_integral_mul_le hf hg

theorem estimate (ha : ∀ i, ContDiff ℝ 1 (A i)) (hp : ∀ i x, 0 < A i x)
    (hq : ∀ i, ContDiff ℝ 1 (q i)) (hz : ∀ x, ∑ i, D i (q i) x = 0)
    (hu : ContDiff ℝ 1 u) (hχ : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hφ : ContDiff ℝ 1 φ) (hl : HasCompactSupport φ) (i : ι)
    (ht : ∀ x ∈ tsupport (D i φ), χ x = 1) :
    (∫ x, u x * D i φ x)^2 ≤
      (∑ j, (3 * (∫ x, A j x * (D j χ x)^2 * u x^2) +
      2 * (∫ x, χ x^2 / A j x * (q j x - A j x * D j u x)^2))) *
        ∫ x, φ x^2 / A i x := by
  have he (x) : u x * D i φ x = u x * χ x * D i φ x := by
    by_cases hx : x ∈ tsupport (D i φ)
    · rw [ht x hx, mul_one]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  simp only [he]
  refine (test_bound (ha i).continuous (hp i) (hu.mul hχ) hk.mul_left hφ hl i).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x =>
      div_nonneg (sq_nonneg _) (hp i x).le))
  have h0 (j : ι) : 0 ≤ ∫ x, A j x * (D j (fun y => u y * χ y) x)^2 :=
    integral_nonneg fun x => mul_nonneg (hp j x).le (sq_nonneg _)
  have hs := Finset.single_le_sum (s := Finset.univ) (fun j _ => h0 j) (Finset.mem_univ i)
  refine hs.trans ((Finset.sum_le_sum fun j _ => coordinate_energy ha hp hq hu hχ hk j).trans_eq ?_)
  have h1 := flux_test hq hz ((hu.mul hχ).mul hχ) hk.mul_left
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, zero_add]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
