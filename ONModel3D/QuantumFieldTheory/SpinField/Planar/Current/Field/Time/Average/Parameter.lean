module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Exponent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Fix the target reduction before choosing the field cap. Its square
is compared with every dyadic block density by the zero-field sliding
bound, including blocks below the separation threshold. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity boxDensity_pos free_at_chi betaChi_pos)
open Scaling.Thermal.Length.Weak (level level_sq)
open Critical (slidingConstant slidingConstant_pos)
variable {C K H a u f θ : ℝ}

structure Small (m : ℕ) (C K a θ f u : ℝ) : Prop where
  row : 4 * C * f^2 ≤ u
  square : f^2 ≤ θ * u
  first : 16 * C * (f^2/u) ≤ θ/4
  field : fieldCost m K * (f^2/u) ≤ a * θ

/-- One cap on the top box bounds the squared field relative to every
smaller dyadic box density. -/
theorem field_cap {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {s N : ℕ} {f : ℝ}, s ≤ N → 0 < f →
      f ≤ ε * level betaChi (2^N) →
      f^2 / boxDensity (XY.freeState betaChi) (2^s) ≤ b := by
  have hs := slidingConstant_pos
  refine ⟨Real.sqrt (b/slidingConstant),by positivity,?_⟩
  intro s N f hN hf he
  have hl : level betaChi (2^N)^2 = boxDensity (XY.freeState betaChi) (2^N) :=
    level_sq ⟨betaChi_pos,le_rfl⟩ _
  have hh := pow_le_pow_left₀ hf.le he 2
  rw [mul_pow,hl,Real.sq_sqrt (by positivity)] at hh
  rw [div_le_iff₀ (boxDensity_pos free_at_chi (by positivity))]
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (NonGaussian.Qualification.density_slide free_at_chi hN)
    (by positivity : 0 ≤ b/slidingConstant)).trans_eq ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ hs.ne']

private theorem small_cap (m : ℕ) (hc : 0 < C) (hk : 0 < K) (ha : 0 < a)
    (ht : 0 < θ) (ht' : θ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {s N : ℕ} {f : ℝ}, s ≤ N → 0 < f →
      f ≤ ε * level betaChi (2^N) →
      Small m C K a θ f (boxDensity (XY.freeState betaChi) (2^s)) := by
  have hK := fieldCost_pos m hk
  have hb : 0 < min θ (min (θ/4 / (16*C)) (a*θ / fieldCost m K)) :=
    lt_min ht (lt_min (by positivity) (by positivity))
  obtain ⟨ε,hε,h⟩ := field_cap hb
  refine ⟨ε,hε,?_⟩
  intro s N f hs hf he
  have hu := boxDensity_pos free_at_chi (by positivity : 0 < (2:ℕ)^s)
  obtain ⟨hθ,h₁,h₂⟩ := le_min_iff.mp (h hs hf he) |>.imp_right le_min_iff.mp
  have hh := (le_div_iff₀' (by positivity : 0 < 16*C)).mp h₁
  refine ⟨?_,(div_le_iff₀ hu).mp hθ,hh,(le_div_iff₀' hK).mp h₂⟩
  have hq : 4 * C * (f^2 / boxDensity (XY.freeState betaChi) (2^s)) ≤ 1 := by
    linarith only [hh,ht']
  rw [← mul_div_assoc,div_le_iff₀ hu,one_mul] at hq
  exact hq

theorem parameter (m : ℕ) (hc : 1 ≤ C) (hk : 1 ≤ K) (H : ℝ) (ha : 0 < a) :
    ∃ θ ε U₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < ε ∧ 1 ≤ U₀ ∧
      (∀ U ≥ U₀, H ≤ θ * U) ∧ siteCost m K (cap C) * θ ≤ a ∧
      ∀ {s N : ℕ} {f : ℝ}, s ≤ N → 0 < f → f ≤ ε * level betaChi (2^N) →
        Small m C K a θ f (boxDensity (XY.freeState betaChi) (2^s)) := by
  have hp := siteCost_pos m (zero_lt_one.trans_le hk) (cap_pos C (zero_le_one.trans hc))
  let θ := min 1 (a / siteCost m K (cap C))
  have ht : 0 < θ := lt_min zero_lt_one (div_pos ha hp)
  have ht' : θ ≤ 1 := min_le_left ..
  obtain ⟨ε,hε,hs⟩ := small_cap m (zero_lt_one.trans_le hc) (zero_lt_one.trans_le hk) ha ht ht'
  exact ⟨θ,ε,max 1 (H/θ),ht,ht',hε,le_max_left ..,
    fun _ h => (div_le_iff₀' ht).mp ((le_max_right ..).trans h),
    (le_div_iff₀' hp).mp (min_le_right ..),hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
