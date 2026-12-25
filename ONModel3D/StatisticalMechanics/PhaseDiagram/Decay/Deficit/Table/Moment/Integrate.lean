module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Weighted

/-! The bound of the conditional mixed tensor in explicit constants: removal of
the weight on the event of a small conditional overlap, extrapolation to weight
one and the crude bound on the complement, non-gaussianity/positive/polynomial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

variable {P S α β : Type} [MeasurableSpace P] [MeasurableSpace S] [Fintype α] [Fintype β]

namespace Data

variable (X : Data P S α β) (π : Measure P) [IsProbabilityMeasure π] (κ : Kernel P S)
  [IsMarkovKernel κ]

/-- The event of a small conditional mean of the overlap. -/
def calm (g : ℝ) : Set P := {p | |center (κ p) (X.U p) (X.H p)| ≤ g}

omit [Fintype β] in
theorem calm_measurable (g : ℝ) : MeasurableSet (X.calm κ g) :=
  (X.center_joint κ).abs.meas measurableSet_Iic

/-- The weight is bounded below on the calm event. -/
theorem integral_calm_weighted_le {M c : ℕ} (hM : Even M) {t T g K : ℝ} (hT : 0 < T) (hTt : T ≤ t)
    (htT : t ≤ 2 * T) (hg : 0 ≤ g)
    (h : ∫ p, partialExp M (t * center (κ p) (X.U p) (X.H p)) *
      (t ^ c / c.factorial * X.weighted κ M t c p) ∂π ≤ K) :
    ∫ p, (X.calm κ g).indicator (X.weighted κ M t c) p ∂π ≤
      Real.exp (2 * T * g) * (c.factorial / T ^ c) * K := by
  have t0 : 0 < t := hT.trans_le hTt
  have f0 : (0:ℝ) < c.factorial := by exact_mod_cast c.factorial_pos
  have hW := X.weighted_bounded κ M t c
  have hL : Bounded fun p => partialExp M (t * center (κ p) (X.U p) (X.H p)) *
      (t ^ c / c.factorial * X.weighted κ M t c p) :=
    (partialExp_bounded (X.center_joint κ) M t).mul (hW.const_mul _)
  have w0 (p) : 0 ≤ X.weighted κ M t c p := tensor_nonneg _ _ _ _ _
  have point (p : P) : (X.calm κ g).indicator (X.weighted κ M t c) p ≤
      Real.exp (2 * T * g) * (c.factorial / T ^ c) *
        (partialExp M (t * center (κ p) (X.U p) (X.H p)) *
          (t ^ c / c.factorial * X.weighted κ M t c p)) := by
    have P0 : 0 ≤ partialExp M (t * center (κ p) (X.U p) (X.H p)) := (Real.exp_pos _).le.trans
      (exp_le_partialExp hM (min_le_right (t * center (κ p) (X.U p) (X.H p)) 0) (min_le_left _ _))
    by_cases hp : p ∈ X.calm κ g
    · rw [Set.indicator_of_mem hp]
      have hp' : |center (κ p) (X.U p) (X.H p)| ≤ g := hp
      have low : Real.exp (-(2 * T * g)) ≤ partialExp M (t * center (κ p) (X.U p) (X.H p)) := by
        refine exp_le_partialExp hM (by rw [neg_nonpos]; positivity) ?_
        have h1 := (abs_le.1 hp').1
        have h2 : t * -g ≤ t * center (κ p) (X.U p) (X.H p) := mul_le_mul_of_nonneg_left h1 t0.le
        nlinarith
      have one : 1 ≤ Real.exp (2 * T * g) * partialExp M (t * center (κ p) (X.U p) (X.H p)) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le)
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have two : 1 ≤ c.factorial / T ^ c * (t ^ c / c.factorial) := by
        rw [show c.factorial / T ^ c * (t ^ c / c.factorial) = t ^ c / T ^ c by field_simp,
          one_le_div (by positivity)]
        exact pow_le_pow_left₀ hT.le hTt c
      calc X.weighted κ M t c p = 1 * 1 * X.weighted κ M t c p := by ring
        _ ≤ (Real.exp (2 * T * g) * partialExp M (t * center (κ p) (X.U p) (X.H p))) *
            (c.factorial / T ^ c * (t ^ c / c.factorial)) * X.weighted κ M t c p := by
          gcongr
          exact w0 p
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hp]
      have := w0 p
      positivity
  refine (integral_mono ((hW.indicator (X.calm_measurable κ g)).integrable _)
    ((hL.const_mul _).integrable _) point).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The extrapolation to weight one on the calm event. -/
theorem integral_calm_moment_le {M c : ℕ} (hM1 : 1 ≤ M) {T g K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (h : ∀ t, T ≤ t → t ≤ 2 * T → ∫ p, (X.calm κ g).indicator (X.weighted κ M t c) p ∂π ≤ K) :
    ∫ p, (X.calm κ g).indicator (X.moment κ c) p ∂π ≤ 144 ^ M * K := by
  obtain ⟨w, hw, hw1⟩ := exists_extrapolation hM1
  have M0 : (0:ℝ) < M := by exact_mod_cast hM1
  let I : ℕ → P → ℝ := fun l => (X.calm κ g).indicator (X.weighted κ M (T * (1 + (l:ℝ) / M)) c)
  have hI (l) : Bounded (I l) := (X.weighted_bounded κ M _ c).indicator (X.calm_measurable κ g)
  set W := ∑ l ∈ range (M + 1), |w l|
  have W0 : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  have point (p : P) : (X.calm κ g).indicator (X.moment κ c) p ≤
      W * ∑ l ∈ range (M + 1), |w l| * I l p := by
    by_cases hp : p ∈ X.calm κ g
    · simp only [I, Set.indicator_of_mem hp]
      exact tensor_extrapolate (κ p) (X.sliceU p) (X.sliceF p)
        (side_bounded (X.sliceU p) (X.sliceH p)) hw T c
    · simp [I, Set.indicator_of_notMem hp]
  refine (integral_mono (((X.moment_bounded κ c).indicator (X.calm_measurable κ g)).integrable _)
    (((Bounded.sum _ fun l => (hI l).const_mul |w l|).const_mul W).integrable _) point).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun l _ => ((hI l).const_mul _).integrable _]
  have each : ∑ l ∈ range (M + 1), ∫ p, |w l| * I l p ∂π ≤ W * K := by
    rw [sum_mul]
    refine sum_le_sum fun l hl => ?_
    rw [integral_const_mul]
    have hl' : (l:ℝ) / M ≤ 1 := (div_le_one M0).2
      (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl))
    have hl0 : 0 ≤ (l:ℝ) / M := by positivity
    exact mul_le_mul_of_nonneg_left (h _ (by nlinarith) (by nlinarith)) (abs_nonneg _)
  calc W * ∑ l ∈ range (M + 1), ∫ p, |w l| * I l p ∂π ≤ W * (W * K) := by gcongr
    _ = W ^ 2 * K := by ring
    _ ≤ (12 ^ M) ^ 2 * K := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num

/-- The crude bound on the complement of the calm event with free weights. -/
theorem integral_wild_moment_le {M c : ℕ} (hc : c ≤ M) {a r f g m n : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hm : 0 < m) (hn : 0 < n)
    (h1 : ∫ p, ∫ s, (∑ i, X.U p s i ^ 2) ^ (8 * M) ∂κ p ∂π ≤ a ^ (8 * M))
    (h2 : ∫ p, ∫ s, (∑ k, X.F p s k ^ 2) ^ 2 ∂κ p ∂π ≤ f ^ 4)
    (h3 : ∫ p, ∫ z, overlap (X.U p) (X.H p) z ^ (8 * M) ∂(κ p).prod (κ p) ∂π ≤ r ^ (8 * M)) :
    ∫ p, (X.calm κ g)ᶜ.indicator (X.moment κ c) p ∂π ≤
      (m * f ^ 4 + m⁻¹ * ((n * (4 ^ (4 * c) * (4 * a ^ (4 * c))) + n⁻¹ * (r / g) ^ (8 * M)) / 2)) / 2 := by
  let B : P → ℝ := fun p => ∫ s, (∑ k, X.F p s k ^ 2) ^ 2 ∂κ p
  let V : P → ℝ := fun p => ∫ s, (∑ i, X.U p s i ^ 2) ^ (4 * c) ∂κ p
  let E : P → ℝ := fun p => ∫ z, overlap (X.U p) (X.H p) z ^ (8 * M) ∂(κ p).prod (κ p)
  have hB : Bounded B := ((Bounded.sum _ fun k => (X.hF k).pow 2).pow 2).kernel κ
  have hV : Bounded V := ((Bounded.sum _ fun i => (X.hU i).pow 2).pow (4 * c)).kernel κ
  have hE : Bounded E := (X.overlap_joint.pow (8 * M)).double κ
  have B0 (p) : 0 ≤ B p := integral_nonneg fun _ => by positivity
  have V0 (p) : 0 ≤ V p := integral_nonneg fun _ => by positivity
  have even8 : Even (8 * M) := ⟨4 * M, by ring⟩
  have E0 (p) : 0 ≤ E p := integral_nonneg fun _ => even8.pow_nonneg _
  have young {x y l : ℝ} (hl : 0 < l) : x * y ≤ (l * x ^ 2 + l⁻¹ * y ^ 2) / 2 := by
    have q := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (l * x) y) (inv_pos.2 hl).le
    rw [show l⁻¹ * (2 * (l * x) * y) = 2 * (x * y) by field_simp,
      show l⁻¹ * ((l * x) ^ 2 + y ^ 2) = l * x ^ 2 + l⁻¹ * y ^ 2 by field_simp] at q
    linarith
  have point (p : P) : (X.calm κ g)ᶜ.indicator (X.moment κ c) p ≤
      (m * B p + m⁻¹ * ((n * (4 ^ (4 * c) * (2 * V p)) + n⁻¹ * ((g ^ (8 * M))⁻¹ * E p)) / 2)) / 2 := by
    by_cases hp : p ∈ X.calm κ g
    · rw [Set.indicator_of_notMem (by simpa using hp)]
      have := B0 p; have := V0 p; have := E0 p
      positivity
    · rw [Set.indicator_of_mem (by simpa using hp)]
      let d : S → ℝ := fun s => ∑ i, dev (κ p) (X.U p) s i ^ 2
      let q : S → ℝ := fun s => ∑ k, X.F p s k ^ 2
      have hd : Bounded d := Bounded.sum _ fun i => (dev_bounded (X.sliceU p) i).pow 2
      have hq : Bounded q := Bounded.sum _ fun k => (X.sliceF p k).pow 2
      have big : 1 ≤ (g ^ (8 * M))⁻¹ * E p := by
        have hp' : g ≤ |center (κ p) (X.U p) (X.H p)| := (not_le.1 hp).le
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        refine (pow_le_pow_left₀ hg.le hp' _).trans ?_
        rw [← integral_overlap (κ p) (X.sliceU p) (X.sliceH p)]
        have hR := overlap_bounded (X.sliceU p) (X.sliceH p)
        refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs _).trans ?_
        refine (pow_integral_le hR.abs (fun _ => abs_nonneg _) _ (8 * M)).trans (le_of_eq ?_)
        simp only [E, even8.pow_abs]
      have hdv : ∫ s, d s ^ (4 * c) ∂κ p ≤ 4 ^ (4 * c) * (2 * V p) :=
        integral_dev_pow_le (κ p) (X.sliceU p) (4 * c)
      have pt (s : S) : d s ^ c * q s ≤
          (m * q s ^ 2 + m⁻¹ * ((n * d s ^ (4 * c) + n⁻¹ * 1) / 2)) / 2 := by
        have y1 := young (x := q s) (y := d s ^ c) hm
        have y2 := young (x := (d s ^ c) ^ 2) (y := 1) hn
        have e : ((d s ^ c) ^ 2) ^ 2 = d s ^ (4 * c) := by rw [← pow_mul, ← pow_mul]; ring_nf
        rw [e, mul_one, one_pow] at y2
        have := mul_le_mul_of_nonneg_left y2 (inv_pos.2 hm).le
        linarith [mul_comm (d s ^ c) (q s)]
      have b1 := (hq.pow 2).const_mul m
      have b2 := (hd.pow (4 * c)).const_mul n
      have b3 := ((b2.add (.const (n⁻¹ * 1))).div_const 2).const_mul m⁻¹
      refine (tensor_one_le (κ p) (X.sliceU p) (X.sliceF p) c).trans ?_
      refine (integral_mono (((hd.pow c).mul hq).integrable _)
        (((b1.add b3).div_const 2).integrable _) pt).trans ?_
      rw [integral_div, integral_add (b1.integrable _) (b3.integrable _), integral_const_mul,
        integral_const_mul, integral_div, integral_add (b2.integrable _) (integrable_const _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      change (m * B p + _) / 2 ≤ _
      gcongr
  have b1 := hB.const_mul m
  have b2 := ((hV.const_mul 2).const_mul (4 ^ (4 * c))).const_mul n
  have b3 := (hE.const_mul (g ^ (8 * M))⁻¹).const_mul n⁻¹
  have b4 := ((b2.add b3).div_const 2).const_mul m⁻¹
  refine (integral_mono (((X.moment_bounded κ c).indicator (X.calm_measurable κ g).compl).integrable _)
    (((b1.add b4).div_const 2).integrable _) point).trans ?_
  rw [integral_div, integral_add (b1.integrable _) (b4.integrable _), integral_const_mul,
    integral_const_mul, integral_div, integral_add (b2.integrable _) (b3.integrable _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have v : ∫ p, V p ∂π ≤ 2 * a ^ (4 * c) :=
    integral_pow_le_of_pow π κ (Bounded.sum _ fun i => (X.hU i).pow 2)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ha (by omega) h1
  have e3 : (g ^ (8 * M))⁻¹ * ∫ p, E p ∂π ≤ (r / g) ^ (8 * M) := by
    rw [div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have v' : 2 * ∫ p, V p ∂π ≤ 4 * a ^ (4 * c) := by linarith
  gcongr

end Data

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
