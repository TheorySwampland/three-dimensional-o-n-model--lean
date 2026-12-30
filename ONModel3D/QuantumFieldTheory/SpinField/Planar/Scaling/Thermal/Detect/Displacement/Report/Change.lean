module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A small second moment in the state gives a small sixth moment on the free
cube, for bounded observables and with one constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory Filter
open Displacement.Odd
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r : ℕ}
    {γ c C d H : ℝ}

theorem square_transfer (hr : ReverseAt β ν r γ c C) (hH : 0 ≤ H)
    (hX : Measurable X) (hs : DependsOn X (box r : Set Site)) (hb : ∀ σ, |X σ| ≤ 2)
    (hn : (∫ σ, |X σ|^2 ∂ν.toMeasure) ≤ Real.exp (-H)) :
    sixth (freeCube β r) X ≤ 64 * (C * Real.exp (-(c * H^γ))) := by
  let F (σ : SpinConfiguration 2) := |X σ|^2 / 4
  have hg : IsBoundedObservable X := ⟨hX,2,hb⟩
  have hF : ∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1 := by
    intro σ
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2
    unfold F
    exact ⟨by positivity, by linarith only [hh]⟩
  have hu : (∫ σ, F σ ∂ν.toMeasure) ≤ Real.exp (-H) := by
    unfold F
    rw [integral_div]
    linarith only [hn, Real.exp_pos (-H)]
  have ht := hr F ((hX.abs.pow_const 2).div_const 4)
    (fun _ _ h => congrArg (fun y : ℝ => |y|^2 / 4) (hs h)) hF H hH hu
  have hi : Integrable F (freeCube β r).toMeasure :=
    ((bounded_pow hg 2).integrable (freeCube β r)).div_const 4
  have hle (σ : SpinConfiguration 2) : |X σ|^6 ≤ 64 * F σ := by
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (hb σ) 4
    calc
      _ = |X σ|^4 * |X σ|^2 := by ring
      _ ≤ (2:ℝ)^4 * |X σ|^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = _ := by unfold F; ring
  refine (integral_mono ((bounded_pow hg 6).integrable (freeCube β r))
    (hi.const_mul 64) hle).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

theorem small_transfer (hγ : 0 < γ) (hc : 0 < c) (hr : ReverseMoment γ c C)
    (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r : ℕ in atTop,
      ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ X : Observable, Measurable X → DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 2) →
      (∫ σ, |X σ|^2 ∂ν.toMeasure) ≤ ε → Odd.moment β r X ≤ d := by
  have ht : Tendsto (fun H : ℝ => 64 * (C * Real.exp (-(c * H^γ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
      ((tendsto_rpow_atTop hγ).const_mul_atTop hc)
    simpa only [Function.comp_def, mul_zero] using (h.const_mul C).const_mul 64
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds hd))).exists
  obtain ⟨R,hR⟩ := eventually_atTop.1 hr
  refine ⟨Real.exp (-H),Real.exp_pos _,?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr β ν hν X hX hs hb hn
  exact (square_transfer (hR (2*r) (by omega) β ν hν) hH hX
    (dependsOn_box_mono (by omega) hs) hb hn).trans h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
