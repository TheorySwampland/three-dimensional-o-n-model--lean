module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Definition
import Mathlib.Tactic

/-! A favorable sign may depend on the entire observed pair.
Summing both nonnegative upper bounds avoids selecting it measurably. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands

open MeasureTheory Finset
open Four.Stream
open Four.Integrate (Pair Mark)
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {L U : Ω → ℝ≥0∞} {T : Bool → Ω → Ω} {P A : ℝ}

theorem sign_le (hU : Measurable U) (hP : 0 ≤ P)
    (hm : ∀ b, Measurable (T b)) (hd : ∀ b, μ.map (T b) ≤ ENNReal.ofReal P • μ)
    (hl : ∀ p, ∃ b, L p ≤ ENNReal.ofReal A * U (T b p)) :
    (∫⁻ p, L p ∂μ) ≤ ENNReal.ofReal (2*P*A) * ∫⁻ p, U p ∂μ := by
  have hx (b : Bool) :
      (∫⁻ p, U (T b p) ∂μ) ≤ ENNReal.ofReal P * ∫⁻ p, U p ∂μ := by
    rw [← lintegral_map hU (hm b), ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' (hd b) le_rfl
  have hu : Measurable fun p => U (T true p) + U (T false p) :=
    (hU.comp (hm true)).add (hU.comp (hm false))
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal A * (U (T true p) + U (T false p)) ∂μ := by
      refine lintegral_mono fun p => ?_
      obtain ⟨b,hb⟩ := hl p
      refine hb.trans (mul_le_mul_right ?_ _)
      cases b
      exacts [le_add_self, le_self_add]
    _ = ENNReal.ofReal A * ((∫⁻ p, U (T true p) ∂μ) + ∫⁻ p, U (T false p) ∂μ) := by
      rw [lintegral_const_mul _ hu, lintegral_add_left
        (show Measurable (fun p => U (T true p)) from hU.comp (hm true))]
    _ ≤ ENNReal.ofReal A * ((ENNReal.ofReal P * ∫⁻ p, U p ∂μ) +
        ENNReal.ofReal P * ∫⁻ p, U p ∂μ) :=
      mul_le_mul_right (add_le_add (hx _) (hx _)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (show 0 ≤ 2*P by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands
end
