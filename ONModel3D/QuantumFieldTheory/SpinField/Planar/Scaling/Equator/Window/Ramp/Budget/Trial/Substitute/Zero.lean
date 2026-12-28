module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Charge
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! A zero information increment identifies positive continuous angular
densities and trial means. A posterior null event is Haar-null along
almost every fiber of the old record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

theorem delta_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : delta a b = 0) : a = b := by
  by_contra hn
  have ht := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hb ha)
    (fun he => hn ((div_eq_one_iff_eq ha.ne').mp he).symm)) ha
  rw [Real.log_div hb.ne' ha.ne', mul_sub a (_ / _), mul_div_cancel₀ _ ha.ne'] at ht
  unfold delta at h
  linarith only [h, ht]

theorem divergence_zero {u v : Pattern 2 Z → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hu' : ∀ z, 0 < u z) (hv' : ∀ z, 0 < v z)
    (h : divergence (reference 2 Z) u v = 0) : u = v := by
  have : (reference 2 Z).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure fun _ : ↥Z => sphereLaw 2
  have he := (integral_eq_zero_iff_of_nonneg
    (fun z => delta_nonneg (hu' z) (hv' z))
    ((continuous_delta hu hv hu' hv').integrable_of_hasCompactSupport (.of_compactSpace _))).mp h
  apply Measure.eq_of_ae_eq (μ := reference 2 Z) _ hu hv
  filter_upwards [he] with z hz
  exact delta_zero (hu' z) (hv' z) hz

theorem bitCost_zero {u v : Fin 2 → ℝ} (hu : ∀ i, |u i| ≤ 1 / 4)
    (hv : ∀ i, |v i| ≤ 1 / 4) (h : bitCost u v = 0) : u = v := by
  have hs := magnetic_lower hu hv
  rw [h, mul_zero] at hs
  funext i
  have hi : (u i - v i) ^ 2 ≤ 0 :=
    (single_le_sum (f := fun j => (u j - v j) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi.antisymm (sq_nonneg _)))

/-- A null set of observed inputs remains null in almost every old
history under the unconditioned product reference on fresh angles. -/
theorem History.fiber (h : History ν U L Z D A)
    {f : Sample → ℝ} (hf : Measurable f) (hu : On (L ∪ Z) D A f)
    (hz : ∀ᵐ p ∂Magnetic.law ν X A, f p = 0) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z, f (fill Z (p,z)) = 0 := by
  let E := {p | f p ≠ 0}
  have e : Exclusion L Z D A E := by
    refine ⟨(measurableSet_eq_fun hf measurable_const).compl, ?_⟩
    intro p q hs hn hm
    exact congrArg (fun x => x ≠ 0) (hu _ _ hs hn hm)
  obtain ⟨hi, he⟩ := e.probability h X
  have hz' : (Magnetic.law ν X A).real E = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp hz)
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun p => ((h.prior X p).share_mem (good E Z p)ᶜ).1) hi).mp (he.trans hz')
  filter_upwards [hzero] with p hp
  apply ae_iff.mpr
  by_contra hn
  have he' : (good E Z p)ᶜ = {z | ¬ f (fill Z (p,z)) = 0} := by
    ext z
    simp [good,E]
  have ht := (h.prior X p).share_pos (G := (good E Z p)ᶜ) (by rwa [he'])
  exact ht.ne' hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
