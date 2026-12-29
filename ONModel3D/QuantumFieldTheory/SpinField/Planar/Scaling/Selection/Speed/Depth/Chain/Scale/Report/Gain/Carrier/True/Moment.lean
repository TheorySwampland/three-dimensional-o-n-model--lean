module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Pure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantity with a small truncated mean and bounded higher moments
has a small moment of every order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem moment_small [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {k : ℕ} (hk : 0 < k)
    (hi : Integrable (fun ω => (1+|X ω|)^(2*k)) μ) :
    Integrable (fun ω => |X ω|^k) μ ∧
    (∫ ω, |X ω|^k ∂μ) ≤ Real.sqrt (∫ ω, min 1 |X ω| ∂μ) * Real.sqrt (∫ ω, (1+|X ω|)^(2*k) ∂μ) := by
  let f (ω : Ω) := Real.sqrt (min 1 |X ω|)
  let g (ω : Ω) := (1+|X ω|)^k
  have hm (ω : Ω) : 0 ≤ min 1 |X ω| := le_min zero_le_one (abs_nonneg _)
  have hf : Measurable f := (measurable_const.min hX.abs).sqrt
  have hg : Measurable g := (measurable_const.add hX.abs).pow_const k
  have hf₂ : (fun ω => f ω^2) = fun ω => min 1 |X ω| := funext fun ω => Real.sq_sqrt (hm ω)
  have hg₂ : (fun ω => g ω^2) = fun ω => (1+|X ω|)^(2*k) := funext fun ω => by
    unfold g
    rw [← pow_mul,mul_comm k 2]
  have hf' : MemLp f 2 μ := by
    refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
    rw [hf₂]
    refine Integrable.of_bound (measurable_const.min hX.abs).aestronglyMeasurable 1
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hm ω)]
    exact min_le_left _ _
  have hg' : MemLp g 2 μ := by
    refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ?_
    rwa [hg₂]
  have hp (ω : Ω) : |X ω|^k ≤ f ω * g ω := by
    have ha := abs_nonneg (X ω)
    have h₁ : |X ω|^k ≤ g ω := pow_le_pow_left₀ ha (by linarith only [ha]) k
    rcases le_total 1 |X ω| with h | h
    · have : f ω = 1 := by
        change Real.sqrt (min 1 |X ω|) = 1
        rw [min_eq_left h,Real.sqrt_one]
      rwa [this,one_mul]
    · have h₂ : |X ω|^k ≤ f ω := by
        change _ ≤ Real.sqrt (min 1 |X ω|)
        rw [min_eq_right h]
        refine (pow_le_of_le_one ha h hk.ne').trans ?_
        exact Real.le_sqrt_of_sq_le (by
          rw [pow_two]
          exact mul_le_of_le_one_left ha h)
      have h₃ : 1 ≤ g ω := one_le_pow₀ (by linarith only [ha])
      exact h₂.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) h₃)
  have hfg : Integrable (fun ω => f ω * g ω) μ := hf'.integrable_mul hg'
  have hk' : Integrable (fun ω => |X ω|^k) μ := by
    refine hfg.mono' (hX.abs.pow_const k).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hp ω
  refine ⟨hk',(integral_mono hk' hfg hp).trans ?_⟩
  have h := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.abs_integral_mul_le_sqrt hf'.integrable_sq hg'.integrable_sq
  rw [hf₂,hg₂] at h
  exact (le_abs_self _).trans h

/-- Exponential moments bound all powers, with room for a constant shift. -/
theorem moment_shift {X Y : Ω → ℝ} (hX : Measurable X) {θ D C : ℝ}
    (hθ : 0 < θ) (hD : 0 ≤ D) (hd : ∀ ω, |X ω - Y ω| ≤ D)
    (hi : Integrable (fun ω => Real.exp (θ*|Y ω|)) μ) (hC : (∫ ω, Real.exp (θ*|Y ω|) ∂μ) ≤ C) (k : ℕ) :
    Integrable (fun ω => (1+|X ω|)^k) μ ∧
    (∫ ω, (1+|X ω|)^k ∂μ) ≤ (1+D)^k * ((k.factorial:ℝ) * ((1+θ)/θ)^k * Real.exp θ * C) := by
  let a := (1+D)^k * ((k.factorial:ℝ) * ((1+θ)/θ)^k * Real.exp θ)
  have ha : 0 ≤ a := by positivity
  have hp (ω : Ω) : (1+|X ω|)^k ≤ a * Real.exp (θ*|Y ω|) := by
    have hy := abs_nonneg (Y ω)
    have h₁ : 1+|X ω| ≤ (1+D)*(1+|Y ω|) := by
      have := abs_sub_abs_le_abs_sub (X ω) (Y ω)
      have := hd ω
      have := mul_nonneg hD hy
      linarith
    have h₂ : (1+|Y ω|)^k ≤ (k.factorial:ℝ) * (1/θ)^k * Real.exp (θ*(1+|Y ω|)) := by
      have he := Real.pow_div_factorial_le_exp (θ*(1+|Y ω|)) (by positivity) k
      rw [div_le_iff₀ (by positivity),mul_pow] at he
      have hθ' : θ^k ≠ 0 := (pow_pos hθ k).ne'
      rw [one_div,inv_pow]
      calc
        _ = (θ^k)⁻¹ * (θ^k * (1+|Y ω|)^k) := by rw [← mul_assoc,inv_mul_cancel₀ hθ',one_mul]
        _ ≤ (θ^k)⁻¹ * (Real.exp (θ*(1+|Y ω|)) * k.factorial) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring
    have h₃ : (1/θ)^k ≤ ((1+θ)/θ)^k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      exact div_le_div_of_nonneg_right (by linarith only [hθ]) hθ.le
    calc
      _ ≤ ((1+D)*(1+|Y ω|))^k := pow_le_pow_left₀ (by positivity) h₁ k
      _ = (1+D)^k * (1+|Y ω|)^k := mul_pow ..
      _ ≤ (1+D)^k * ((k.factorial:ℝ) * ((1+θ)/θ)^k * Real.exp (θ*(1+|Y ω|))) := by
        refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (by positivity)
        gcongr
      _ = _ := by
        rw [show θ*(1+|Y ω|) = θ + θ*|Y ω| by ring,Real.exp_add]
        unfold a
        ring
  have hm : Measurable fun ω => (1+|X ω|)^k := (measurable_const.add hX.abs).pow_const k
  have hint : Integrable (fun ω => (1+|X ω|)^k) μ := by
    refine (hi.const_mul a).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hp ω
  refine ⟨hint,(integral_mono hint (hi.const_mul a) hp).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hC ha).trans_eq (by unfold a; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
