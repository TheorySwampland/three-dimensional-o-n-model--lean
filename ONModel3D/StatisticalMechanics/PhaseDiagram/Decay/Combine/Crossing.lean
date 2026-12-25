module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The combination of all outputs over real sequences, following the argument
of non-gaussianity/summable/tower.md under quadratic growth. In the logarithmic
level `v = - log u` a halving costs a fixed mass of `μ` against one logarithm,
so the level grows slower than any multiple of `log j`. Every fixed increase of
the level costs one constant factor of `m`. The contact bound is then not
summable. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter
open scoped Topology

theorem exists_crossing {v : ℕ → ℝ} {t : ℝ} {a j : ℕ} (haj : a ≤ j) (ha : v a ≤ t)
    (hj : t < v j) : ∃ i, a ≤ i ∧ i < j ∧ v i ≤ t ∧ t < v (i + 1) := by
  induction j, haj using Nat.le_induction with
  | base => exact absurd hj ha.not_gt
  | succ j hj' ih =>
    by_cases h : t < v j
    · obtain ⟨i, h₁, h₂, h₃⟩ := ih h
      exact ⟨i, h₁, h₂.trans (Nat.lt_succ_self _), h₃⟩
    · exact ⟨j, hj', Nat.lt_succ_self _, not_lt.mp h, hj⟩

/-- Every halving is paid by a separate block of `μ`. -/
theorem level_le {v μ : ℕ → ℝ} {c : ℝ} {a : ℕ} (hc : 0 < c) (hμ : ∀ j, 0 ≤ μ j)
    (step : ∀ j ≥ a, v (j + 1) ≤ v j + 1 / 4)
    (halving : ∀ i ≥ a, ∀ j > i, v i + Real.log 2 ≤ v j →
      c ≤ Real.log (2 + (j - i : ℕ)) * ∑ k ∈ Finset.Ico i j, μ k) {j : ℕ} (hj : a ≤ j) :
    v j ≤ v a + 1 + Real.log (2 + j) * (∑ k ∈ Finset.Ico a j, μ k) / c := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hs (i k : ℕ) : 0 ≤ ∑ l ∈ Finset.Ico i k, μ l := Finset.sum_nonneg fun l _ => hμ l
    have hp (i : ℕ) : 0 ≤ Real.log (2 + (i : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
    rcases le_or_gt (v j) (v a + 1) with h | h
    · have := div_nonneg (mul_nonneg (hp j) (hs a j)) hc.le
      linarith
    have h₂ := Real.log_two_lt_d9
    have h₃ := Real.log_two_gt_d9
    obtain ⟨i, hi, hij, hl, hu⟩ := exists_crossing (t := v j - Real.log 2) hj
      (by linarith) (by linarith)
    have h₄ := ih i hij hi
    have h₅ := step i hi
    have h₆ := halving i hi j hij (by linarith)
    have hm : (i : ℝ) ≤ j := by exact_mod_cast hij.le
    have hm' : ((j - i : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le _ _
    have h₇ : Real.log (2 + i) * (∑ k ∈ Finset.Ico a i, μ k) ≤
        Real.log (2 + j) * ∑ k ∈ Finset.Ico a i, μ k :=
      mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (hs _ _)
    have h₈ : Real.log (2 + (j - i : ℕ)) * (∑ k ∈ Finset.Ico i j, μ k) ≤
        Real.log (2 + j) * ∑ k ∈ Finset.Ico i j, μ k :=
      mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (hs _ _)
    have h₉ : Real.log (2 + i) * (∑ k ∈ Finset.Ico a i, μ k) / c + 1 ≤
        Real.log (2 + j) * (∑ k ∈ Finset.Ico a j, μ k) / c := by
      rw [← Finset.sum_Ico_consecutive μ hi hij.le, mul_add, div_add_one hc.ne']
      exact div_le_div_of_nonneg_right (add_le_add h₇ (h₆.trans h₈)) hc.le
    linarith

theorem step_sum {v : ℕ → ℝ} {ε : ℝ} {a : ℕ} (step : ∀ j ≥ a, |v (j + 1) - v j| ≤ ε)
    {i : ℕ} (hi : a ≤ i) (n : ℕ) : v (i + n) ≤ v i + n * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (abs_le.mp (step (i + n) (by omega))).2
    rw [← add_assoc]
    push_cast
    linarith

/-- One fixed factor is paid for every increase `η` of the level. -/
theorem cost_le {v l : ℕ → ℝ} {η L A : ℝ} {a M : ℕ} (hη : 0 < η) (hL : 0 ≤ L)
    (upper : ∀ j ≥ a, v a ≤ v j + η)
    (step : ∀ j ≥ a, |v (j + 1) - v j| ≤ η / (M + 1))
    (cross : ∀ i ≥ a, ∀ j ≥ i + M, |v j - v i| ≤ 2 * η → l j ≤ l i + L)
    (base : ∀ j ≤ a + M, l j ≤ A) {j : ℕ} (hj : a ≤ j) :
    l j ≤ A + L + L / η * (v j - v a + η) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hr : 0 ≤ L / η * (v j - v a + η) :=
      mul_nonneg (div_nonneg hL hη.le) (by linarith [upper j hj])
    rcases le_or_gt j (a + M) with h | h
    · linarith [base j h]
    rcases le_or_gt (v j) (v a + η) with h' | h'
    · have h₁ := cross a le_rfl j h.le
        (abs_le.mpr ⟨by linarith [upper j hj], by linarith⟩)
      linarith [base a (Nat.le_add_right _ _)]
    obtain ⟨i, hi, hij, hl, hu⟩ := exists_crossing (t := v j - η) hj (by linarith) (by linarith)
    have hM : (0 : ℝ) < M + 1 := by positivity
    have hs : η / (M + 1) ≤ η := div_le_self hη.le (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have h₁ : i + M ≤ j := by
      by_contra! hn
      have h₂ := step_sum step hi (j - i)
      rw [Nat.add_sub_cancel' hij.le] at h₂
      have h₃ : ((j - i : ℕ) : ℝ) < M + 1 := by exact_mod_cast (by omega : j - i < M + 1)
      have h₄ := mul_lt_mul_of_pos_right h₃ (div_pos hη hM)
      rw [mul_div_cancel₀ _ hM.ne'] at h₄
      linarith
    have h₂ := (abs_le.mp (step i hi)).2
    have h₃ := cross i hi j h₁ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h₄ := ih i hij hi
    have h₅ : L / η * (v i - v a + η) + L ≤ L / η * (v j - v a + η) := by
      calc
        _ = L / η * (v i + η - v a + η) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL hη.le)
    linarith

/-- All hypotheses are needed at large indices only. -/
theorem false_of_eventually {u m D μ : ℕ → ℝ} (hu : ∀ j, 0 < u j)
    (hm : ∀ᶠ j in atTop, 0 < m j)
    (adjacent : Tendsto (fun j => u (j + 1) / u j) atTop (𝓝 1))
    (upper : ∀ η > 0, ∃ j₀, ∀ i ≥ j₀, ∀ j ≥ i, u j ≤ (1 + η) * u i)
    (hμ : ∀ j, 0 ≤ μ j) (sμ : Summable μ)
    (halving : ∃ c > 0, ∃ j₀, ∀ a ≥ j₀, ∀ b > a, u b ≤ u a / 2 →
      c ≤ Real.log (2 + (b - a : ℕ)) * ∑ j ∈ Finset.Ico a b, μ j)
    (cross : ∃ δ > 0, ∃ M j₀ : ℕ, ∃ C > 0, ∀ i ≥ j₀, ∀ j ≥ i + M,
      |u j / u i - 1| ≤ δ → m i ≤ C * m j)
    (sD : Summable D)
    (contact : ∃ C > 0, ∀ᶠ j : ℕ in atTop, m j ^ 2 ≤ C * Real.sqrt j * D j) : False := by
  obtain ⟨c, hc, j₁, halving⟩ := halving
  obtain ⟨δ, hδ, M, j₂, C, hC, cross⟩ := cross
  obtain ⟨K, hK, contact⟩ := contact
  let v (j : ℕ) := -Real.log (u j)
  let l (j : ℕ) := -Real.log (m j)
  let η := min (δ / 4) (1 / 2)
  let L := max (Real.log C) 0
  have hη : 0 < η := by positivity
  have hη₁ : 4 * η ≤ δ := by linarith [min_le_left (δ / 4) (1 / 2)]
  have hη₂ : 2 * η ≤ 1 := by linarith [min_le_right (δ / 4) (1 / 2)]
  have hL : 0 ≤ L := le_max_right _ _
  have hr (i j : ℕ) : u j / u i = Real.exp (-(v j - v i)) := by
    rw [← Real.exp_log (div_pos (hu j) (hu i)), Real.log_div (hu j).ne' (hu i).ne']
    congr 1
    ring
  have hv : Tendsto (fun j => |v (j + 1) - v j|) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp adjacent).abs
    rw [Real.log_one, abs_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, hr, Real.log_exp, abs_neg]
  obtain ⟨j₃, upper⟩ := upper (Real.exp η - 1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hη))
  have ht : Tendsto (fun i => ∑' k, μ (k + i)) atTop (𝓝 0) := tendsto_sum_nat_add μ
  have hσ : 0 < c * η / (4 * (L + 1)) := by positivity
  obtain ⟨j₄, hj₄⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds (by positivity :
    0 < min (1 / 4) (η / (M + 1)))))
  obtain ⟨j₅, hj₅⟩ := eventually_atTop.mp hm
  obtain ⟨a, ha, ha'⟩ := ((ht.eventually (gt_mem_nhds hσ)).and
    (eventually_ge_atTop (j₁ + j₂ + j₃ + j₄ + j₅))).exists
  have hmass (j : ℕ) : ∑ k ∈ Finset.Ico a j, μ k ≤ c * η / (4 * (L + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine le_trans ?_ ha.le
    simp only [add_comm a]
    exact ((summable_nat_add_iff a).mpr sμ).sum_le_tsum _ fun k _ => hμ _
  have hup (i j : ℕ) (hi : a ≤ i) (hij : i ≤ j) : v i ≤ v j + η := by
    have h := upper i (by omega) j hij
    rw [add_sub_cancel, ← div_le_iff₀ (hu i), hr, Real.exp_le_exp] at h
    linarith
  have hstep (j : ℕ) (hj : a ≤ j) : |v (j + 1) - v j| ≤ η / (M + 1) :=
    (hj₄ j (by omega)).le.trans (min_le_right _ _)
  have hlevel (j : ℕ) (hj : a ≤ j) := level_le hc hμ (v := v) (a := a) (fun j hj => by
      have h := (abs_le.mp ((hj₄ j (by omega)).le.trans (min_le_left _ _))).2
      linarith) (fun i hi j hij hl => halving i (by omega) j hij (by
      have h := hr i j
      rw [div_eq_iff (hu i).ne'] at h
      rw [h, div_eq_mul_inv, mul_comm (u i)]
      refine mul_le_mul_of_nonneg_right ?_ (hu i).le
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹), Real.exp_le_exp, Real.log_inv]
      linarith)) hj
  obtain ⟨A, hA⟩ : ∃ A, ∀ j ≤ a + M, l j ≤ A := by
    obtain ⟨A, hA⟩ := ((Finset.range (a + M + 1)).image l).bddAbove
    exact ⟨A, fun j hj => hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (by omega))))⟩
  have hcost (j : ℕ) (hj : a ≤ j) := cost_le (l := l) hη hL (fun j hj => hup a j le_rfl hj) hstep
    (fun i hi j hij hl => by
      have hx : |-(v j - v i)| ≤ 1 := by rw [abs_neg]; exact hl.trans hη₂
      have h₁ := cross i (by omega) j hij (by
        rw [hr]
        refine (Real.abs_exp_sub_one_le hx).trans ?_
        rw [abs_neg]
        linarith)
      have h₂ := hj₅ i (by omega)
      have h₃ := hj₅ j (by omega)
      have h₄ := Real.log_le_log h₂ h₁
      rw [Real.log_mul hC.ne' h₃.ne'] at h₄
      have h₅ := le_max_left (Real.log C) 0
      change -Real.log (m j) ≤ -Real.log (m i) + L
      linarith) hA hj
  let B := A + L + L / η * (1 + η)
  have hB (j : ℕ) (hj : a ≤ j) : l j ≤ B + Real.log (2 + j) / 4 := by
    have hlog : 0 ≤ Real.log (2 + (j : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h₁ : v j - v a + η ≤ 1 + η + Real.log (2 + j) * (η / (4 * (L + 1))) := by
      have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmass j) hlog) hc.le
      rw [show Real.log (2 + (j : ℝ)) * (c * η / (4 * (L + 1))) / c =
        Real.log (2 + j) * (η / (4 * (L + 1))) by field_simp] at h₂
      linarith [hlevel j hj]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (div_nonneg hL hη.le)
    have h₄ : L / η * (Real.log (2 + j) * (η / (4 * (L + 1)))) ≤ Real.log (2 + j) / 4 := by
      rw [show L / η * (Real.log (2 + (j : ℝ)) * (η / (4 * (L + 1)))) =
        Real.log (2 + j) / 4 * (L / (L + 1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have h₅ := hcost j hj
    rw [mul_add] at h₃
    linarith
  have hsum : Summable fun j : ℕ => 1 / ((j + 2 : ℕ) : ℝ) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun j => K * Real.exp (2 * B) * D j)
      (sD.mul_left _) ?_
    filter_upwards [contact, hm, eventually_ge_atTop a] with j h₁ h₂ h₃
    have hj : (0 : ℝ) < 2 + j := by positivity
    have h₄ : Real.exp (-(2 * B)) / Real.sqrt (2 + j) ≤ m j ^ 2 := by
      have h := hB j h₃
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hj, ← Real.exp_sub,
        ← Real.exp_log (pow_pos h₂ 2), Real.exp_le_exp, Real.log_pow]
      change -Real.log (m j) ≤ _ at h
      have hlog : 0 ≤ Real.log (2 + (j : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
      push_cast
      linarith
    have hs : Real.sqrt j ≤ Real.sqrt (2 + j) := Real.sqrt_le_sqrt (by linarith)
    have hD : 0 < D j := pos_of_mul_pos_right ((pow_pos h₂ 2).trans_le h₁) (by positivity)
    have h₅ := (h₄.trans h₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hK.le) hD.le)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hj), show K * Real.sqrt (2 + j) * D j * Real.sqrt (2 + j) =
      K * D j * (Real.sqrt (2 + j) * Real.sqrt (2 + j)) by ring, Real.mul_self_sqrt hj.le,
      Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)] at h₅
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    push_cast
    linarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hsum)

theorem false_of_crossing {u m D μ : ℕ → ℝ} (hu : ∀ j, 0 < u j ∧ u j ≤ 1) (hm : ∀ j, 0 < m j)
    (adjacent : Tendsto (fun j => u (j + 1) / u j) atTop (𝓝 1))
    (upper : ∀ η > 0, ∃ j₀, ∀ i ≥ j₀, ∀ j ≥ i, u j ≤ (1 + η) * u i)
    (hμ : ∀ j, 0 ≤ μ j) (sμ : Summable μ)
    (halving : ∃ c > 0, ∃ j₀, ∀ a ≥ j₀, ∀ b > a, u b ≤ u a / 2 →
      c ≤ Real.log (2 + (b - a : ℕ)) * ∑ j ∈ Finset.Ico a b, μ j)
    (cross : ∃ δ > 0, ∃ M j₀ : ℕ, ∃ C > 0, ∀ i ≥ j₀, ∀ j ≥ i + M,
      |u j / u i - 1| ≤ δ → m i ≤ C * m j)
    (hD : ∀ j, 0 ≤ D j) (sD : Summable D)
    (contact : ∃ C, ∀ j ≥ 1, m j ^ 2 ≤ C * Real.sqrt j * D j) : False := by
  obtain ⟨C, hC⟩ := contact
  refine false_of_eventually (fun j => (hu j).1) (.of_forall hm) adjacent upper hμ sμ halving
    cross sD ⟨max C 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  exact (hC j hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (hD j))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
end
