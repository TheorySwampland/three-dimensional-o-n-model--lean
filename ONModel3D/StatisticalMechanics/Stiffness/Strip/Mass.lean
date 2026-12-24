module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Level
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Grid
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean of the raised heights over the source with a smooth weight of mean zero
is small, so the coefficient of the constant source is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Stiffness.Compact (lift average meanErgodic lowerTail tendsto_average_one)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

/-- Where the coefficients do not vanish, the offset is at most the mean of the source. -/
theorem abs_offset_le_mass (β : ℝ) (E : Axes N) (n : ℕ) {c d₀ : ℝ} (hc : 0 < c) (hd : 0 < d₀)
    (L R : ℕ) (g : Site → ℝ) (η : SpinConfiguration N) :
    |offset β E n c d₀ L R g η| ≤ |mass β E L R g η| / c := by
  by_cases h : lead β E n c d₀ L R η = 0
  · rw [offset, h, zero_mul, abs_zero]
    positivity
  · have h1 := (of_gate_ne_zero hc hd h).1
    have h2 := lead_mem β E n c d₀ L R η
    rw [offset, abs_mul, abs_div, abs_of_nonneg h2.1, abs_of_pos (hc.trans_le h1)]
    exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (hc.trans_le h1).le) h2.2).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc h1)

/-- The mean of the raised heights with a smooth weight of mean zero is small. -/
theorem tendsto_mass (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (hL : 1 ≤ L)
    {g : RealTest} (hg : Within L g) (hg1 : ∀ x, |g x| ≤ 1) (h0 : ∫ x, g x = 0) :
    Tendsto (fun R : ℕ => ∫ η, |mass β E L R (sample R g) η| ∂(shade E ν).toMeasure) atTop (𝓝 0) := by
  let m := ⟪E.p, magnetization ν⟫_ℝ
  obtain ⟨C, c, hC, hc, hraise⟩ := exists_raise hβ.le E.norm_p (Span.hasDecay hβ hν ha).1
  have hsm (R : ℕ) (x : Site) : |sample R g x| ≤ 1 := hg1 _
  let U (R : ℕ) (σ : SpinConfiguration N) : ℝ := average L R g fun x => (lift β E x σ - m) * 1
  have hrep : Tendsto (fun R : ℕ => ∫ σ, |U R σ| ∂ν.toMeasure) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Compact.exists_replace_small (meanErgodic hβ hν ha)
      (Compact.elliptic hβ (lowerTail hβ hν ha)) (fun _ => 1) 0 hg (half_pos hε)] with R hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    refine (hR (fun _ _ => 1) ⟨fun x => ⟨aestronglyMeasurable_const, fun q => by simp, fun q => by simp⟩,
      fun F => by simp⟩).trans_lt (half_lt_self hε)
  have hone : Tendsto (fun R : ℕ => |m| * |average L R g (fun _ => 1)|) atTop (𝓝 0) := by
    have h := (tendsto_average_one hg).abs.const_mul |m|
    rwa [h0, abs_zero, mul_zero] at h
  let S (R : ℕ) : ℝ := Real.exp (-(c * ((L * R : ℕ) : ℝ) ^ (1/4 : ℝ)))
  have hS : Tendsto S atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℕ => L * R) atTop atTop :=
      tendsto_id.const_mul_atTop' (by omega : 0 < L)
    refine ((Retain.tendsto_stretch hc).comp h1).congr fun R => ?_
    rw [Function.comp_apply, Retain.stretch]
  have hlim : Tendsto (fun R : ℕ => ∫ σ, |U R σ| ∂ν.toMeasure + |m| * |average L R g (fun _ => 1)| +
      (2 * (L:ℝ) + 1) ^ 3 * (C * S R)) atTop (𝓝 0) := by
    have h := (hrep.add hone).add ((hS.const_mul C).const_mul ((2 * (L:ℝ) + 1) ^ 3))
    rw [mul_zero, mul_zero, add_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun R => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  let r (x : Site) (η : SpinConfiguration N) : ℝ :=
    Span.raised β (zone L R) (amplitude E.p η) x - height β 0 (amplitude E.p η) x
  have hr0 (x) (η) : 0 ≤ r x η := sub_nonneg.mpr (Span.height_le_raised hβ.le (amplitude_nonneg' _ _) _ _)
  have hrm (x) : Measurable (r x) := by
    have h : Measurable fun η : SpinConfiguration N =>
        Span.raised β (zone L R) (amplitude E.p η) x := by
      simpa only [Span.lifted_some] using Span.measurable_lifted hβ.le (some (zone L R)) E.p x
    exact h.sub (measurable_height' hβ.le E.p x)
  have hri (x) : Integrable (r x) (shade E ν).toMeasure :=
    Integrable.of_bound (hrm x).aestronglyMeasurable 1 (.of_forall fun η => by
      rw [Real.norm_of_nonneg (hr0 x η)]
      have h1 := raised_mem hβ.le (zone L R) E.norm_p η x
      have h2 := height_mem hβ.le E η x
      change Span.raised β (zone L R) (amplitude E.p η) x - height β 0 (amplitude E.p η) x ≤ 1
      linarith [h1.2, h2.1])
  have hUm : Measurable (U R) := by
    refine (Finset.measurable_fun_sum _ fun x _ => Measurable.const_mul ?_ _).div_const _
    exact ((measurable_height' hβ.le E.p x).sub_const _).mul_const _
  have hUi : Integrable (fun η => |U R η|) (shade E ν).toMeasure := by
    refine Integrable.of_bound hUm.abs.aestronglyMeasurable
      ((∑ x ∈ box (L * R), (1 + |m|)) / (R:ℝ) ^ 3) (.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |(∑ x ∈ box (L * R), _) / _| ≤ _
    rw [abs_div, abs_of_pos hR0]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => ?_)) hR0.le
    change |sample R g x * ((lift β E x η - m) * 1)| ≤ 1 + |m|
    rw [mul_one, abs_mul]
    have h2 := height_mem hβ.le E η x
    refine (mul_le_of_le_one_left (abs_nonneg _) (hsm R x)).trans ((abs_sub _ _).trans ?_)
    change |height β 0 (amplitude E.p η) x| + |m| ≤ _
    rw [abs_of_nonneg h2.1]
    linarith [h2.2]
  have key (η : SpinConfiguration N) : |mass β E L R (sample R g) η| ≤
      |U R η| + |m| * |average L R g (fun _ => 1)| + (∑ x ∈ box (L * R), r x η) / (R:ℝ) ^ 3 := by
    have e1 : mass β E L R (sample R g) η = U R η + m * average L R g (fun _ => 1) +
        (∑ x ∈ box (L * R), sample R g x * r x η) / (R:ℝ) ^ 3 := by
      change (∑ x ∈ box (L * R), _) / _ = (∑ x ∈ box (L * R), _) / _ +
        m * ((∑ x ∈ box (L * R), _) / _) + _
      rw [mul_div_assoc', Finset.mul_sum, ← add_div, ← add_div, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
      change _ = sample R g x * ((height β 0 (amplitude E.p η) x - m) * 1) + m * (sample R g x * 1) +
        sample R g x * (Span.raised β (zone L R) (amplitude E.p η) x - height β 0 (amplitude E.p η) x)
      ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_mul])) ?_)
    rw [abs_div, abs_of_pos hR0]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => ?_)) hR0.le
    rw [abs_mul, abs_of_nonneg (hr0 x η)]
    exact mul_le_of_le_one_left (hr0 x η) (hsm R x)
  have hsi : Integrable (fun η => (∑ x ∈ box (L * R), r x η) / (R:ℝ) ^ 3) (shade E ν).toMeasure :=
    (integrable_finsetSum _ fun x _ => hri x).div_const _
  have hbig : Integrable (fun η => |U R η| + |m| * |average L R g (fun _ => 1)| +
      (∑ x ∈ box (L * R), r x η) / (R:ℝ) ^ 3) (shade E ν).toMeasure :=
    (hUi.add (integrable_const _)).add hsi
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hbig (.of_forall key)).trans ?_
  rw [integral_add (by exact hUi.add (integrable_const _)) hsi, integral_add hUi (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_finsetSum _ fun x _ => hri x,
    integral_env hUm.abs fun σ => by simp only [U, lift, amplitude_p_cover]]
  refine add_le_add le_rfl ?_
  have h2 (x : Site) (hx : x ∈ box (L * R)) : ∫ η, r x η ∂(shade E ν).toMeasure ≤ C * S R := by
    refine hraise (zone L R) x (L * R) fun y hy => ?_
    rw [Geometry.mem_move_box] at hy
    rw [zone, Pressure.box_mem_iff]
    rw [Pressure.box_mem_iff] at hx
    intro j
    have h3 := abs_le.mp (hy j)
    have h4 := hx j
    push_cast at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum h2) hR0.le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (card_ratio hL hR).2 (mul_nonneg hC (Real.exp_pos _).le)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
