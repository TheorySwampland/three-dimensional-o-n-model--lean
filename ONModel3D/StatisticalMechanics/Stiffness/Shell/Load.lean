module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Count
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Split
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-! The sum of a power of the weights over a finite set, where weights above a
threshold are left out, has all moments of the order of the volume, for every
power below 9/5, continuity/scalar-variance/shell.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Site → Ω → ℝ} {r τ : ℝ}

/-- The weight where it is at most τ. -/
def tame (D : Site → Ω → ℝ) (τ : ℝ) (x : Site) (ω : Ω) : ℝ≥0∞ :=
  {ω | D x ω ≤ τ}.indicator (fun ω => ENNReal.ofReal (D x ω)) ω

theorem measurable_tame (hD : ∀ x, Measurable (D x)) (τ : ℝ) (x : Site) :
    Measurable (tame D τ x) :=
  (hD x).ennreal_ofReal.indicator (measurableSet_le (hD x) measurable_const)

/-- The bound for the norm of one dyadic level. -/
def level (r : ℝ) (j : ℕ) : ℝ := 2 ^ r * ((2 * j + 1) ^ 3 * ((2:ℝ) ^ (r - 9/5)) ^ j)

theorem level_pos (r : ℝ) (j : ℕ) : 0 < level r j := by unfold level; positivity

theorem summable_level (hr : r < 9/5) : Summable (level r) := by
  have h : ‖(2:ℝ) ^ (r - 9/5)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1 (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k h
  have h2 := (((h1 3).mul_left 8).add ((h1 2).mul_left 12)).add (((h1 1).mul_left 6).add (h1 0))
  refine Summable.mul_left _ (h2.congr fun j => ?_)
  ring

theorem level_eq (j : ℕ) :
    ENNReal.ofReal (((2:ℝ) ^ (j + 1)) ^ r) * rarity j = ENNReal.ofReal (level r j) := by
  have h : ((2 * j + 1) ^ 3 : ℝ≥0∞) = ENNReal.ofReal ((2 * j + 1) ^ 3) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_one]
  rw [rarity, h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), level]
  congr 1
  rw [← Real.rpow_natCast 2 (j + 1), ← Real.rpow_natCast 2 j, ← Real.rpow_natCast _ j,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
    mul_left_comm, mul_left_comm ((2:ℝ) ^ r), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 2
  push_cast
  ring

omit [MeasurableSpace Ω] in
/-- One weight is bounded by the sum of its dyadic levels. -/
theorem tame_rpow_le (hr : 0 ≤ r) (x : Site) (ω : Ω) : tame D τ x ω ^ r ≤
    1 + ∑' j : ℕ, (if (2:ℝ) ^ j ≤ τ then ENNReal.ofReal (((2:ℝ) ^ (j + 1)) ^ r) else 0) *
      {ω | (2:ℝ) ^ j < D x ω}.indicator 1 ω := by
  by_cases h1 : D x ω ≤ τ
  swap
  · rw [tame, Set.indicator_of_notMem h1]
    exact (ENNReal.rpow_le_one zero_le_one hr).trans le_self_add
  rw [tame, Set.indicator_of_mem h1]
  rcases le_or_gt (D x ω) 1 with h2 | h2
  · exact (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr h2) hr).trans le_self_add
  obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (zero_lt_one.trans h2) (one_lt_two (α := ℝ))
  have h3 : 0 ≤ n := by
    by_contra h
    have h4 : (2:ℝ) ^ (n + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    linarith [hn.2]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h3
  have h4 : (2:ℝ) ^ j < D x ω := by simpa using hn.1
  have h5 : D x ω ≤ (2:ℝ) ^ (j + 1) := by exact_mod_cast hn.2
  refine le_trans ?_ (le_add_of_nonneg_of_le zero_le (le_tsum _ j))
  rw [ite_eq_left (h4.le.trans h1), Set.indicator_of_mem h4, Pi.one_apply, mul_one,
    ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans h2.le) hr]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (zero_le_one.trans h2.le) h5 hr)

variable [IsProbabilityMeasure μ]

/-- All moments of the sum of a power of the weights below the threshold. -/
theorem IsLoose.exists_load (h : IsLoose μ D) (hD : ∀ x, Measurable (D x)) (hr : 0 ≤ r)
    (hr' : r < 9/5) (k : ℕ) (hk : 1 ≤ k) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (B : Finset Site) (v : ℝ≥0∞)
      (τ : ℝ), B.card ≤ v → 1 ≤ v * ENNReal.ofReal (τ ^ (-(9/5) : ℝ)) →
        ∫⁻ ω, (∑ x ∈ B, tame D τ x ω ^ r) ^ (k:ℝ) ∂μ ≤ K * v ^ (k:ℝ) := by
  obtain ⟨K, hK, hc⟩ := h.exists_count hD k
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ k := zero_le_one.trans hk1
  let W := ∑' j, ENNReal.ofReal (level r j)
  have hW : W ≠ ⊤ := (summable_level hr').tsum_ofReal_lt_top.ne
  refine ⟨2 ^ ((k:ℝ) - 1) * (1 + K * W ^ (k:ℝ)), ?_, fun B v τ hB hv => ?_⟩
  · have h1 : (2:ℝ≥0∞) ^ ((k:ℝ) - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness)
    have h2 : W ^ (k:ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hk0 hW
    exact ENNReal.mul_ne_top h1 (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hK h2⟩)
  let a (j : ℕ) : ℝ≥0∞ := if (2:ℝ) ^ j ≤ τ then ENNReal.ofReal (((2:ℝ) ^ (j + 1)) ^ r) else 0
  let G (j : ℕ) (ω : Ω) : ℝ≥0∞ := a j * heavy D B j ω
  have hG (j : ℕ) : Measurable (G j) := (measurable_heavy hD B j).const_mul _
  have h1 (ω : Ω) : ∑ x ∈ B, tame D τ x ω ^ r ≤ v + ∑' j, G j ω := by
    refine (Finset.sum_le_sum fun x _ => tame_rpow_le hr x ω).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine add_le_add hB (le_of_eq ?_)
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun j => ?_
    simp only [G, heavy, Finset.mul_sum]
    rfl
  have h2 (j : ℕ) : ∫⁻ ω, G j ω ^ (k:ℝ) ∂μ ≤ K * v ^ (k:ℝ) * ENNReal.ofReal (level r j) ^ (k:ℝ) := by
    simp only [G, a]
    split_ifs with hj
    · have h3 : 1 ≤ v * ENNReal.ofReal (((2:ℝ) ^ j) ^ (-(9/5) : ℝ)) := by
        refine hv.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hj (by norm_num)
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hk0]
      rw [lintegral_const_mul _ ((measurable_heavy hD B j).pow_const _)]
      simp only [ENNReal.rpow_natCast]
      refine (mul_le_mul_right (hc B v j hB h3) _).trans (le_of_eq ?_)
      rw [← level_eq]
      ring
    · simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hk1)]
  have h3 := lintegral_tsum_rpow (fun j => (hG j).aemeasurable) hk1
    (fun j => (ENNReal.ofReal_pos.mpr (level_pos r j)).ne') (fun j => ENNReal.ofReal_ne_top) h2
  have hm : Measurable fun ω => (∑' j, G j ω) ^ (k:ℝ) := (Measurable.tsum hG).pow_const _
  calc ∫⁻ ω, (∑ x ∈ B, tame D τ x ω ^ r) ^ (k:ℝ) ∂μ
      ≤ ∫⁻ ω, 2 ^ ((k:ℝ) - 1) * (v ^ (k:ℝ) + (∑' j, G j ω) ^ (k:ℝ)) ∂μ :=
        lintegral_mono fun ω => (ENNReal.rpow_le_rpow (h1 ω) hk0).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hk1)
    _ = 2 ^ ((k:ℝ) - 1) * (v ^ (k:ℝ) + ∫⁻ ω, (∑' j, G j ω) ^ (k:ℝ) ∂μ) := by
        rw [lintegral_const_mul _ (hm.const_add _), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ 2 ^ ((k:ℝ) - 1) * (v ^ (k:ℝ) + K * v ^ (k:ℝ) * W ^ (k:ℝ)) :=
        mul_le_mul_right (add_le_add le_rfl h3) _
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
