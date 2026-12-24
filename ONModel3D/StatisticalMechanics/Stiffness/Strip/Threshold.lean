module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The coefficient of the potential tends to one and the coefficient of the constant
source tends to zero in the mean, continuity/balance.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (lift)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

/-- continuity/balance.md (3): for a suitable choice of the two thresholds the first
coefficient tends to one and the second tends to zero, in the mean. -/
theorem exists_level (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hs : Span.HasSpan β E ν n)
    (hn : 1 ≤ n) (hL : 1 ≤ L) : ∃ c d₀ : ℝ, 0 < c ∧ 0 < d₀ ∧
      Tendsto (fun R : ℕ => ∫ η, |lead β E n c d₀ L R η - 1| ∂(shade E ν).toMeasure) atTop (𝓝 0) ∧
      ∀ g : RealTest, Within L g → (∀ x, |g x| ≤ 1) → ∫ x, g x = 0 →
        Tendsto (fun R : ℕ => ∫ η, |offset β E n c d₀ L R (sample R g) η| ∂(shade E ν).toMeasure)
          atTop (𝓝 0) := by
  let m := ⟪E.p, magnetization ν⟫_ℝ
  have hm : 0 < m := ha.positive
  obtain ⟨D, hD, hDi, hcost⟩ := tendsto_cost hβ hν hs.moment
  have hD0 : 0 < D := one_pos.trans_le hD
  let c := 2 * m
  let d₀ := 2 * D * (2 * (L:ℝ) + 1) ^ 3
  have hc : 0 < c := by positivity
  have hd : 0 < d₀ := by positivity
  refine ⟨c, d₀, hc, hd, ?_, fun g hg hg1 h0 => ?_⟩
  · have hLR : Tendsto (fun R : ℕ => L * R) atTop atTop :=
      tendsto_id.const_mul_atTop' (by omega : 0 < L)
    have h1 := (tendsto_level hβ hν ha).comp hLR
    have h2 := hcost.comp hLR
    have hlim : Tendsto (fun R : ℕ => 2 / m * ∫ σ, |boxAverage (L * R) (lift β E 0) σ - m| ∂ν.toMeasure +
        1 / D * ∫ σ, |boxAverage (L * R) (Span.cost β E n 0) σ - D| ∂ν.toMeasure) atTop (𝓝 0) := by
      have h := (h1.const_mul (2 / m)).add (h2.const_mul (1 / D))
      rw [mul_zero, mul_zero, add_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun R => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max 1 (Span.reach n))] with R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR2 : Span.reach n ≤ R := (le_max_right _ _).trans hR
    have hR3 : R ≤ L * R := Nat.le_mul_of_pos_left R hL
    have hi1 := (integral_boxAverage_le hν.stationary (L * R) (Integrable.of_bound
      (μ := ν.toMeasure) (f := lift β E 0) (measurable_height' hβ.le E.p 0).aestronglyMeasurable 1
      (.of_forall fun σ => by
        have h := height_mem hβ.le E σ 0
        change |height β 0 (amplitude E.p σ) 0| ≤ 1
        rw [abs_of_nonneg h.1]
        exact h.2)) m).1
    have hi2 := (integral_boxAverage_le hν.stationary (L * R) hDi D).1
    have hj1 : Integrable (fun σ => 2 / m * |boxAverage (L * R) (lift β E 0) σ - m|) ν.toMeasure :=
      (hi1.sub (integrable_const _)).abs.const_mul _
    have hj2 : Integrable (fun σ => 1 / D * |boxAverage (L * R) (Span.cost β E n 0) σ - D|)
        ν.toMeasure := (hi2.sub (integrable_const _)).abs.const_mul _
    have hlm := measurable_lead hβ.le E hn c d₀ L R
    rw [integral_env (hlm.sub_const 1).abs fun σ => by rw [lead_cover], ← integral_const_mul,
      ← integral_const_mul, ← integral_add hj1 hj2]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hj1.add hj2) ?_
    have hae : ∀ᵐ σ ∂ν.toMeasure, ∀ z, 0 < height β 0 (amplitude E.p σ) z ∧
        0 < height β 0 (amplitude E.q σ) z := by
      filter_upwards [Color.ae_positive hβ hν ha] with σ hσ z
      exact ⟨(hσ z).1.2.2, (hσ z).2.2.2⟩
    filter_upwards [hae] with σ hσ
    have hR0 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
    have hcard := card_ratio hL hR1
    have hl := lead_mem β E n c d₀ L R σ
    have hle : |lead β E n c d₀ L R σ - 1| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hl.2])]
      linarith [hl.1]
    have hA0 : 0 ≤ 2 / m * |boxAverage (L * R) (lift β E 0) σ - m| := by positivity
    have hB0 : 0 ≤ 1 / D * |boxAverage (L * R) (Span.cost β E n 0) σ - D| := by positivity
    change _ ≤ 2 / m * |boxAverage (L * R) (lift β E 0) σ - m| +
      1 / D * |boxAverage (L * R) (Span.cost β E n 0) σ - D|
    by_cases hA : m / 2 ≤ boxAverage (L * R) (lift β E 0) σ
    swap
    · have h3 : m / 2 ≤ |boxAverage (L * R) (lift β E 0) σ - m| := by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith [not_le.mp hA]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / m)
      have h5 : 2 / m * (m / 2) = 1 := by field_simp
      linarith
    by_cases hB : boxAverage (L * R) (Span.cost β E n 0) σ ≤ 2 * D
    swap
    · have h3 : D ≤ |boxAverage (L * R) (Span.cost β E n 0) σ - D| := by
        refine le_trans ?_ (le_abs_self _)
        linarith [not_le.mp hB]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / D)
      have h5 : 1 / D * D = 1 := by field_simp
      linarith
    have h1 : lead β E n c d₀ L R σ = 1 := by
      refine gate_eq_one hc hd ?_ ?_
      · have h3 : ∑ x ∈ box (L * R), lift β E x σ ≤ ∑ x ∈ box (L * R), (1 : Site → ℝ) x *
            Span.raised β (zone L R) (amplitude E.p σ) x := Finset.sum_le_sum fun x _ => by
          rw [Pi.one_apply, one_mul]
          exact Span.height_le_raised hβ.le (amplitude_nonneg' _ _) _ x
        rw [boxAverage_eq (fun x σ => by
          change height β 0 _ 0 = height β 0 _ x
          rw [Retain.height_shift hβ.le, add_zero])] at h3
        refine le_trans ?_ (div_le_div_of_nonneg_right h3 hR0.le)
        rw [mul_div_assoc]
        have h4 := mul_le_mul hA hcard.1 (by norm_num) ((half_pos hm).le.trans hA)
        change 2 * (2 * m) ≤ _
        linarith
      · have h3 : ∑ x ∈ box (L * R), Span.raisedCost β E n (zone L R) x σ ≤
            ∑ x ∈ box (L * R), Span.cost β E n x σ := Finset.sum_le_sum fun x hx => by
          refine (Span.cost_sub_le hβ hn hσ fun y hy => ?_).1.2
          rw [Geometry.mem_move_box] at hy
          rw [zone, Pressure.box_mem_iff]
          rw [Pressure.box_mem_iff] at hx
          intro j
          have h4 := abs_le.mp (hy j)
          have h5 := hx j
          have h6 : (Span.reach n : ℤ) ≤ (L * R : ℕ) := by exact_mod_cast hR2.trans hR3
          push_cast at h4 h5 h6 ⊢
          constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
        rw [boxAverage_eq (f := Span.cost β E n) (fun x σ => by rw [cost_shift hβ.le, add_zero])] at h3
        refine (div_le_div_of_nonneg_right h3 hR0.le).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul hB hcard.2 (by positivity) (by positivity)
    rw [h1, sub_self, abs_zero]
    exact add_nonneg hA0 hB0
  · have h1 := (tendsto_mass hβ hν ha hL hg hg1 h0).div_const c
    rw [zero_div] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun R => integral_nonneg fun _ => abs_nonneg _) fun R => ?_
    change _ ≤ (∫ η, |mass β E L R (sample R g) η| ∂(shade E ν).toMeasure) / c
    rw [← integral_div]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ?_
      (.of_forall fun η => abs_offset_le_mass β E n hc hd L R _ η)
    refine (Integrable.of_bound (measurable_mass hβ.le E L R _).abs.aestronglyMeasurable
      ((box (L * R)).card / (R:ℝ) ^ 3) (.of_forall fun η => ?_)).div_const c
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_mass_le hβ.le E L R (fun x => hg1 _) η).trans ?_
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans_eq
      (by simp)) (by positivity)
    rw [Pi.one_apply, one_mul]
    exact (raised_mem hβ.le _ E.norm_p η x).2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
