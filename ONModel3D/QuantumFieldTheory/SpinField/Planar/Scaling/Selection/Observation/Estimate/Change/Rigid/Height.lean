module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Exponential

/-! # Price after refreshing the height and absorbing the annulus volume -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

open Response.Annulus (Budget)
open Filter

variable {J K E a P M : ℝ} {F : Height.Label → ℝ} {L : ℕ}

/-- The coefficient in front of the variation is fixed over a
refresh of the height. The fourth root only acts on that variation. -/
theorem height (hJ : 0 ≤ J) (hf : Budget F E) (L : ℕ) :
    Budget (fun η => J * (Real.sqrt (Real.sqrt (F η)) + Real.exp (-((L:ℝ)^2) / 4)))
      (J * (Real.sqrt (Real.sqrt E) + Real.exp (-((L:ℝ)^2) / 4))) := by
  obtain ⟨hi,he⟩ := Response.Price.quarter_integral hf.integrable hf.nonneg
  have hw := integrable_const (μ := Height.law.toMeasure) (Real.exp (-((L:ℝ)^2) / 4))
  refine ⟨fun _ => by positivity, (hi.add hw).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi hw, integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (he.trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hf.mean))) le_rfl) hJ

def decay (a : ℝ) := min (a / 8) (1 / 4)

theorem decay_pos (ha : 0 < a) : 0 < decay a :=
  lt_min (by positivity) (by norm_num)

/-- Absorb the cubic annulus prefactor before taking the quarter
power. The dimension can still vary with the mesh at this stage. -/
theorem height_exponential (P : ℝ) (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, ∀ {D J : ℝ} {L : ℕ} {F : Height.Label → ℝ}, 1 ≤ D → 0 ≤ J →
      M ≤ L → Budget F (D * (6 * (P * M ^ (3 : ℝ) * Real.exp (-(a * M))))) →
      Budget (fun η => J * (Real.sqrt (Real.sqrt (F η)) + Real.exp (-((L:ℝ)^2) / 4)))
        (2 * J * D * Real.exp (-(decay a * M))) := by
  filter_upwards [Mesh.Root.Block.absorb (6 * P) 3 ha, eventually_ge_atTop (1:ℝ)]
    with M he hM D J L F hd hj hL hf
  have hm := zero_le_one.trans hM
  have hn := zero_le_one.trans hd
  have hx : 6 * (P * M ^ (3 : ℝ) * Real.exp (-(a * M))) ≤ Real.exp (-(a/2*M)) := by
    simpa only [mul_assoc] using he
  have hr : Real.sqrt (Real.sqrt (D * (6 * (P * M ^ (3 : ℝ) * Real.exp (-(a*M)))))) ≤
      D * Real.exp (-(decay a * M)) := by
    have hw := mul_le_mul_of_nonneg_left hx hn
    refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hw)).trans ?_
    rw [Real.sqrt_mul hn, Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.exp_half, ← Real.exp_half]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) hn
    · have h₁ : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hd
      exact (Real.sqrt_le_self_iff.mpr (.inr h₁)).trans (Real.sqrt_le_self_iff.mpr (.inr hd))
    · linarith only [mul_le_mul_of_nonneg_right
        (show decay a ≤ a / 8 from min_le_left _ _) hm]
  have hl : Real.exp (-((L:ℝ)^2) / 4) ≤ D * Real.exp (-(decay a * M)) := by
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hd)
    apply Real.exp_le_exp.mpr
    have hq := hL.trans (le_self_pow₀ (hM.trans hL) (by decide : (2:ℕ) ≠ 0))
    linarith only [hq,mul_le_mul_of_nonneg_right
      (show decay a ≤ 1 / 4 from min_le_right _ _) hm]
  exact (height hj hf L).mono
    ((mul_le_mul_of_nonneg_left (add_le_add hr hl) hj).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
