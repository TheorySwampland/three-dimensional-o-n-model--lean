module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Blend
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! For a positive density of mean one, a small expectation of its
negative logarithm controls all angular tests bounded by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Equator.Prior.Volume (haar integrable)
open scoped Topology

variable {S J T A B : Finset Site} {X Y Z R : Reading} {ε : ℝ}

private theorem point {r t : ℝ} (hr : 0 < r) :
    2*t * |1-r| ≤ (r - 1 - Real.log r) + 2*t^2*(r+1) := by
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have h₁ : s^2 = r := Real.sq_sqrt hr.le
  have h₂ : Real.log r ≤ 2*(s-1) := by
    rw [← h₁,Real.log_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs) (by norm_num)
  have h₃ : (s-1)^2 ≤ r-1-Real.log r := by nlinarith only [h₁,h₂]
  have h₄ : t^2*(s+1)^2 ≤ t^2*(2*(r+1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [h₁,sq_nonneg (s-1)]) (sq_nonneg _)
  have h₅ : |1-r| = |1-s| * (s+1) := by
    rw [← h₁,← abs_of_pos (show 0 < s+1 by positivity),← abs_mul]
    congr 1
    ring
  rw [h₅]
  have h₆ := sq_nonneg (|1-s| - t*(s+1))
  rw [sub_sq,sq_abs,mul_pow] at h₆
  nlinarith only [h₃,h₄,h₆]

theorem log_loss (hc : Continuous R) (hp : ∀ σ, 0 < R σ)
    (h₁ : (∫ σ, R σ ∂vacuum) = 1)
    (h₂ : -(∫ σ, Real.log (R σ) ∂vacuum) ≤ ε^2/4)
    (he : 0 < ε) (hx : Valid X) :
    |(∫ σ, X σ ∂vacuum) - ∫ σ, R σ * X σ ∂vacuum| ≤ ε := by
  let t := ε/4
  have ht : 0 < t := div_pos he (by norm_num)
  have hr := Equator.Prior.Volume.integrable hc vacuum
  have hl := Equator.Prior.Volume.integrable (hc.log (fun σ => (hp σ).ne')) vacuum
  have hu := hr.mul_bdd hx.1.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hx.abs σ))
  have hi := integrable_const (μ := vacuum) (1:ℝ)
  have hf := (hr.sub' hi).sub' hl
  have hg : Integrable (fun σ => R σ + 1) vacuum := hr.add hi
  have hh := integral_mono (((hx.int vacuum).sub' hu).abs.const_mul (2*t))
    (hf.add (hg.const_mul (2*t^2))) fun σ => by
      change 2*t * |X σ - R σ * X σ| ≤ R σ - 1 - Real.log (R σ) + 2*t^2*(R σ + 1)
      have hu' : |X σ - R σ * X σ| ≤ |1 - R σ| := by
        rw [show X σ - R σ * X σ = (1-R σ)*X σ by ring,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hx.abs σ)
      exact (mul_le_mul_of_nonneg_left hu' (by positivity)).trans (point (t := t) (hp σ))
  rw [integral_const_mul,integral_add' hf (hg.const_mul _),integral_const_mul,
    integral_sub (hr.sub' hi) hl,integral_sub hr hi,integral_add hr hi,h₁,integral_const,
    probReal_univ,one_smul] at hh
  rw [← integral_sub (hx.int vacuum) hu]
  refine abs_integral_le_integral_abs.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  refine hh.trans ?_
  unfold t
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
