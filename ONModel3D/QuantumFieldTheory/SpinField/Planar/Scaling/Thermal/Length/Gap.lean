module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Rigidity
import all ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Rigid

/-! Rigidity in a moving mass window. The spectral profile turns
saturation of a single dilation into the Newton covariance, and
compactness then gives a single loss for all sufficiently large rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Decay.Flat OrderedPhase.Spectral
open scoped Topology

/-- The continuum covariance in just one fixed direction. -/
def Newton (P : FieldLaw 2) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂P.toMeasure) =
      c * OrderedPhase.newtonPair f g

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.strict (h : InWindow D P) (hr : RotationalVariance P first) (hn : ¬ Newton P) :
    (∫ ω, (ω (componentTest 0 wide))^2 ∂P.toMeasure) <
      32 * (∫ ω, (ω (componentTest 0 plateau))^2 ∂P.toMeasure) := by
  obtain ⟨_,_,hp⟩ := h.profile
  obtain ⟨_,_,_,_,hl⟩ := h
  exact lt_of_not_ge fun he => hn (hp.newton_of_flat hr (fun n f => (hl.2 n f).1)
    plateauBump.hasCompactSupport integral_plateau_ne_zero wide_apply he)

theorem reading_half (β : Band) (j : ℕ) :
    1 / 2 ≤ reading (input β).positive.twoPoint_nonneg plateau j := by
  simpa using reading_lower (input β) j

theorem reading_four (β : Band) (j : ℕ) :
    4 ≤ reading (input β).positive.twoPoint_nonneg wide j := by
  have hb := in_band β.property
  have hm := mono hb (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j))
  rw [reading_wide]
  have he := (one_le_div (positive hb (2^j))).mpr hm
  exact (show (4 : ℝ) = 8 * 1 * (1 / 2) by norm_num).trans_le
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) (reading_half β (j+1))
      (by norm_num) (mul_nonneg (by norm_num) (zero_le_one.trans he)))

/-- A pointwise exclusion of the Newton case already yields uniformity
in the temperature, the radius, and the choice of subsequence. -/
theorem uniform_loss
    (hr : ∀ P, InWindow D P → RotationalVariance P first)
    (hn : ∀ P, InWindow D P → ¬ Newton P) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ β : Band, ∀ j ≥ N, (2 : ℝ)^j * m β ≤ D →
      δ ≤ loss (input β).positive.twoPoint_nonneg (j+1) -
        loss (input β).positive.twoPoint_nonneg j := by
  by_contra! h
  choose b u hu hm ha using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (by positivity) i
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  obtain ⟨k,P,hk,hl⟩ := extract b u
  have hP : InWindow D P := ⟨b ∘ k, u ∘ k, ht.comp hk.tendsto_atTop, fun i => hm (k i), hl⟩
  have hs := hP.strict (hr P hP) (hn P hP)
  have hv := tendsto_reading (b := b ∘ k) (u := u ∘ k) hl plateau
  have hw := tendsto_reading (b := b ∘ k) (u := u ∘ k) hl wide
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
    (ge_of_tendsto' hv fun i => reading_half _ _)
  have hq := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (ge_of_tendsto' hw fun i => reading_four _ _)
  have hle := le_of_tendsto_of_tendsto'
    (((hv.logb (b := 2) hp.ne').const_add 5).sub (hw.logb hq.ne'))
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop)
    (fun i => by simpa only [Function.comp_apply,loss_step (input (b (k i)))] using (ha (k i)).le)
  have hlt := Real.logb_lt_logb one_lt_two hq hs
  rw [Real.logb_mul (by norm_num) hp.ne', show (32 : ℝ) = 2^5 by norm_num,
    NonGaussian.Budget.logb_two_pow, Nat.cast_ofNat] at hlt
  linarith only [hlt,hle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
