module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Tilt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The integral along the rotation of one spin up to the end of the quadrant. A
function of the decreasing coordinate which vanishes at zero is recovered from
its derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set
open scoped ENNReal

variable {a b θ : ℝ}

/-- The rotation stays inside the quadrant up to an explicit angle. -/
theorem sub_pos_iff (ha : 0 < a) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < b * Real.cos θ - a * Real.sin θ ↔ θ < Real.arctan (b / a) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have h : θ = Real.arctan (Real.tan θ) := (Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2).symm
  rw [h, Real.arctan_lt_arctan_iff, ← h, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hc ha, sub_pos,
    mul_comm a]

theorem sub_at_end (ha : 0 < a) : b * Real.cos (Real.arctan (b / a)) -
    a * Real.sin (Real.arctan (b / a)) = 0 := by
  have hc := Real.cos_arctan_pos (b / a)
  have h : Real.sin (Real.arctan (b / a)) = b / a * Real.cos (Real.arctan (b / a)) := by
    have := Real.tan_arctan (b / a)
    rwa [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at this
  rw [h]
  field_simp
  ring

theorem coordinate_nonneg (ha : 0 < a) (hb : 0 < b) (hθ : θ ∈ Icc 0 (Real.arctan (b / a))) :
    0 ≤ b * Real.cos θ - a * Real.sin θ ∧ 0 < a * Real.cos θ + b * Real.sin θ := by
  have hT : Real.arctan (b / a) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hθ2 : θ < Real.pi / 2 := hθ.2.trans_lt hT
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ2⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos])
  refine ⟨?_, add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb.le hs)⟩
  rcases hθ.1.eq_or_lt with rfl | h0
  · simp [hb.le]
  · rcases hθ.2.eq_or_lt with h1 | h1
    · rw [h1, sub_at_end ha]
    · exact ((sub_pos_iff ha ⟨h0, hθ2⟩).mpr h1).le

/-- The integral of the derivative along the rotation, with a decreasing weight. -/
theorem lintegral_sweep (ha : 0 < a) (hb : 0 < b) {f f' w w' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (h0 : f 0 = 0) (hn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hn' : ∀ t, 0 ≤ t → 0 ≤ f' t) (hw : ∀ θ, HasDerivAt w (w' θ) θ)
    (hwn : ∀ θ ∈ Icc 0 (Real.arctan (b / a)), 0 ≤ w θ)
    (hwd : ∀ θ ∈ Icc 0 (Real.arctan (b / a)), w' θ ≤ 0) :
    ∫⁻ θ in Ioo 0 (Real.pi / 2), (if 0 < b * Real.cos θ - a * Real.sin θ then
      ENNReal.ofReal (-w' θ * f (b * Real.cos θ - a * Real.sin θ) +
        w θ * ((a * Real.cos θ + b * Real.sin θ) * f' (b * Real.cos θ - a * Real.sin θ))) else 0) =
      ENNReal.ofReal (w 0 * f b) := by
  let T := Real.arctan (b / a)
  have hT : 0 < T := Real.arctan_pos.mpr (div_pos hb ha)
  have hT2 : T < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  let g (θ : ℝ) := -(w θ * f (b * Real.cos θ - a * Real.sin θ))
  let g' (θ : ℝ) := -w' θ * f (b * Real.cos θ - a * Real.sin θ) +
    w θ * ((a * Real.cos θ + b * Real.sin θ) * f' (b * Real.cos θ - a * Real.sin θ))
  have hd (θ : ℝ) (hθ : θ ∈ Icc 0 T) : HasDerivAt g (g' θ) θ := by
    have h1 : HasDerivAt (fun θ => b * Real.cos θ - a * Real.sin θ)
        (b * -Real.sin θ - a * Real.cos θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul b).sub ((Real.hasDerivAt_sin θ).const_mul a)
    have h2 := (hf _ (coordinate_nonneg ha hb hθ).1).comp θ h1
    refine ((hw θ).mul h2).neg.congr_deriv ?_
    simp only [g', Function.comp_apply]
    ring
  have hg' (θ : ℝ) (hθ : θ ∈ Icc 0 T) : 0 ≤ g' θ := by
    have h1 := coordinate_nonneg ha hb hθ
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr (hwd θ hθ)) (hn _ h1.1))
      (mul_nonneg (hwn θ hθ) (mul_nonneg h1.2.le (hn' _ h1.1)))
  have hc : ContinuousOn g (Icc 0 T) := fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt
  have hi : IntegrableOn g' (Ioc 0 T) := intervalIntegral.integrableOn_deriv_of_nonneg hc
    (fun θ hθ => hd θ ⟨hθ.1.le, hθ.2.le⟩) fun θ hθ => hg' θ ⟨hθ.1.le, hθ.2.le⟩
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hc
    (fun θ hθ => hd θ ⟨hθ.1.le, hθ.2.le⟩)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hi)
  have hend : g T - g 0 = w 0 * f b := by
    simp only [g, T, sub_at_end ha, h0]
    simp
  calc _ = ∫⁻ θ in Ioo 0 (Real.pi / 2), (Ioo 0 T).indicator (fun θ => ENNReal.ofReal (g' θ)) θ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
        by_cases h : θ < T
        · rw [ite_eq_left ((sub_pos_iff ha hθ).mpr h),
            indicator_of_mem (show θ ∈ Ioo 0 T from ⟨hθ.1, h⟩)]
        · rw [ite_eq_right (mt (sub_pos_iff ha hθ).mp h),
            indicator_of_notMem fun hm : θ ∈ Ioo 0 T => h hm.2]
    _ = ∫⁻ θ in Ioc 0 T, ENNReal.ofReal (g' θ) := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_right hT2.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    _ = ENNReal.ofReal (∫ θ in Ioc 0 T, g' θ) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioc
          fun θ hθ => hg' θ ⟨hθ.1.le, hθ.2⟩)).symm
    _ = _ := by rw [← intervalIntegral.integral_of_le hT.le, hsub, hend]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
