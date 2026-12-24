module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Sparse
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic
import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Update
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Cap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A product of amplitudes over distinct sites is rarely small in a Gibbs state.
The density of a finite pattern is bounded by a power of a constant, and the
inverse square root of one amplitude is integrable, road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A nonnegative reading of a finite pattern in a Gibbs state costs at most a
constant for each site against independent uniform spins. -/
theorem integral_observe_le (hβ : 0 ≤ β) (hν : IsGibbsState β ν) (I : Finset Site)
    {G : C(Pattern N I, ℝ)} (hG : ∀ η, 0 ≤ G η) :
    ∫ σ, observe G σ ∂ν.toMeasure ≤ Real.exp (12 * β) ^ I.card * ∫ η, G η ∂reference N I := by
  let e : Spin N := ExternalField.unit ⟨0, N.pos⟩
  have hf : IsFieldGibbs β e 0 ν := ExternalField.isFieldGibbs_zero.mpr hν
  have h (σ : SpinConfiguration N) : fieldResample β e 0 I (observe G) σ ≤
      Real.exp (12 * β) ^ I.card * ∫ η, G η ∂reference N I := by
    have hc : fieldResample β e 0 I (observe G) σ =
        fieldExpectation β e 0 I (fun x => (σ x).val) G := by
      refine congrArg (fieldExpectation β e 0 I fun x => (σ x).val) (funext fun η => ?_)
      exact congrArg G (funext fun i => dite_eq_left i.property)
    rw [hc]
    have := Frozen.expectation_le_reference hβ le_rfl e I σ G.continuous hG
    rwa [mul_zero, add_zero] at this
  rw [ExternalField.Recovery.fieldGibbs_iff.mp hf I I G]
  refine (integral_mono ((continuous_fieldResample β e 0 I
    (observe G)).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)
    h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- The amplitudes at distinct sites have a small product with a small probability. -/
theorem exists_product (N : ℕ+) (hβ : 0 ≤ β) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ (v : Spin N)
      (I : Finset Site) (q : ℝ), 0 < q →
        ν.toMeasure.real {σ | ∏ x ∈ I, |⟪v.val, (σ x).val⟫_ℝ| ≤ q} ≤ 2 * √q * B ^ I.card := by
  obtain ⟨B, hB, h⟩ := exists_level N
  refine ⟨Real.exp (12 * β) * B, one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by positivity)) hB, fun ν hν v I q hq => ?_⟩
  let K := Real.exp (12 * β) * B
  let E (n : ℕ) : Set (SpinConfiguration N) :=
    {σ | ∏ x ∈ I, max |⟪v.val, (σ x).val⟫_ℝ| ((1/4) ^ n) < 4 * q}
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => ⟪v.val, (σ x).val⟫_ℝ :=
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))
  have hE (n : ℕ) : ν.toMeasure.real (E n) ≤ 2 * √q * K ^ I.card := by
    let G : C(Pattern N I, ℝ) := ⟨fun η => ∏ i, level n ⟪v.val, (η i).val⟫_ℝ,
      continuous_finsetProd _ fun i _ => (continuous_level n).comp
        (continuous_const.inner (continuous_subtypeVal.comp (continuous_apply i)))⟩
    have hG (η) : 0 ≤ G η := Finset.prod_nonneg fun i _ => (level_pos _ _).le
    have hm : MeasurableSet (E n) := (isOpen_lt (continuous_finsetProd _ fun x _ =>
      (hc x).abs.max continuous_const) continuous_const).measurableSet
    have h1 : ν.toMeasure.real (E n) ≤ ∫ σ, 2 * √q * observe G σ ∂ν.toMeasure := by
      rw [← integral_indicator_one hm]
      refine integral_mono ((integrable_const (1:ℝ)).indicator hm)
        (((observe G).continuous.const_mul _).integrable_of_hasCompactSupport
          (.of_compactSpace _)) fun σ => ?_
      by_cases hσ : σ ∈ E n
      · rw [Set.indicator_of_mem hσ, Pi.one_apply]
        have he : observe G σ = (√(∏ x ∈ I, max |⟪v.val, (σ x).val⟫_ℝ| ((1/4) ^ n)))⁻¹ := by
          change ∏ i : ↥I, level n ⟪v.val, (σ i.val).val⟫_ℝ = _
          rw [Finset.prod_coe_sort I fun x => level n ⟪v.val, (σ x).val⟫_ℝ, Real.sqrt_prod _
            fun x _ => (abs_nonneg _).trans (le_max_left _ _), ← Finset.prod_inv_distrib]
          rfl
        have hp : 0 < ∏ x ∈ I, max |⟪v.val, (σ x).val⟫_ℝ| ((1/4:ℝ) ^ n) :=
          Finset.prod_pos fun x _ => lt_max_of_lt_right (by positivity)
        rw [he, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hp), one_mul]
        refine (Real.sqrt_le_sqrt (Set.mem_ofPred_eq.mp hσ).le).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
      · rw [Set.indicator_of_notMem hσ]
        exact mul_nonneg (by positivity) (hG _)
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_observe_le hβ hν I hG).trans ?_) (by positivity)
    have h2 : (∫ η, G η ∂reference N I) =
        (∫ s, level n ⟪v.val, s.val⟫_ℝ ∂sphereLaw N) ^ I.card := by
      have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ↥I => sphereLaw N)
        fun _ s => level n ⟪v.val, s.val⟫_ℝ
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at this
      exact this
    rw [h2, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun s => (level_pos _ _).le))
      (mul_le_mul_of_nonneg_left (h v n) (Real.exp_pos _).le) _
  have hsub : {σ : SpinConfiguration N | ∏ x ∈ I, |⟪v.val, (σ x).val⟫_ℝ| ≤ q} ⊆ ⋃ n, E n := by
    intro σ hσ
    have ht : Tendsto (fun n : ℕ => ∏ x ∈ I, max |⟪v.val, (σ x).val⟫_ℝ| ((1/4:ℝ) ^ n)) atTop
        (𝓝 (∏ x ∈ I, max |⟪v.val, (σ x).val⟫_ℝ| 0)) :=
      tendsto_finsetProd _ fun x _ => tendsto_const_nhds.max
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h0 (x : Site) : max |⟪v.val, (σ x).val⟫_ℝ| 0 = |⟪v.val, (σ x).val⟫_ℝ| :=
      max_eq_left (abs_nonneg _)
    simp only [h0] at ht
    have hlt : ∏ x ∈ I, |⟪v.val, (σ x).val⟫_ℝ| < 4 * q := by
      have := Set.mem_ofPred_eq.mp hσ
      linarith only [this, hq]
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hlt).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hmono : Monotone E := fun m n hmn σ hσ => by
    refine lt_of_le_of_lt ?_ (Set.mem_ofPred_eq.mp hσ)
    exact Finset.prod_le_prod₀ (fun x _ => (abs_nonneg _).trans (le_max_left _ _)) fun x _ =>
      max_le_max le_rfl (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hmn)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have hl := (ENNReal.tendsto_toReal (measure_ne_top ν.toMeasure (⋃ n, E n))).comp
    (tendsto_measure_iUnion_atTop (μ := ν.toMeasure) hmono)
  exact le_of_tendsto' hl hE

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
