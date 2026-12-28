module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Ray

/-! # Geometry of a two-leg ray in the primary chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

namespace Ray

local notation "p₀" => basis 2

variable {y : Space} {s t : ℝ}

theorem admissible (hy : ‖y‖ = 1) (hs : 0 < s) (hs' : s < 1) (ht : 1 < t) :
    Gap.Free.Motion.Admissible p₀ ![s • y,t • y] := by
  have h₁ : ‖s • y‖ = s := by rw [norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_pos hs]
  have h₂ : ‖t • y‖ = t := by
    rw [norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_pos (one_pos.trans ht)]
  have hne : s • y ≠ t • y := fun he =>
    (hs'.trans ht).ne ((h₁.symm.trans (congrArg norm he)).trans h₂)
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  · intro i he
    have hn := (congrArg norm he).trans norm_zero
    fin_cases i
    · exact hs.ne' (h₁.symm.trans hn)
    exact (one_pos.trans ht).ne' (h₂.symm.trans hn)
  intro i he
  have hn := (congrArg norm he).trans ((norm_neg _).trans (basis_unit _))
  fin_cases i
  · exact hs'.ne (h₁.symm.trans hn)
  exact ht.ne' (h₂.symm.trans hn)

def initial (y : Space) := ![(1/2:ℝ) • y,(5/2:ℝ) • y]

theorem generic (hy : ‖y‖ = 1) : Gap.Free.Motion.Generic p₀ (initial y) := by
  intro i j he
  have hn := (congrArg norm he).trans (basis_unit _)
  fin_cases i <;> fin_cases j <;>
    norm_num [initial,← sub_smul,norm_smul,hy] at hn

theorem moved (y : Space) (t : ℝ) :
    translated (initial y) (-initial y 0 + t • y) = ![t • y,(2 + t) • y] := by
  funext i
  fin_cases i
  · exact add_neg_cancel_left _ _
  change (5/2:ℝ) • y + (-((1/2:ℝ) • y) + t • y) = (2+t) • y
  rw [← neg_smul,← add_smul,← add_smul]
  congr 1
  ring

theorem scaled (y : Space) (ht : t < 2) :
    dilation t • ![t • y,(2:ℝ) • y] =
      translated (initial y) (-initial y 0 + (t*dilation t) • y) := by
  rw [moved]
  have he : dilation t * 2 = 2 + t * dilation t := by
    unfold dilation
    field_simp
    ring
  funext i
  fin_cases i
  · exact (smul_smul ..).trans (congrArg (fun r : ℝ => r • y) (mul_comm ..))
  exact (smul_smul ..).trans (congrArg (fun r : ℝ => r • y) he)

theorem scaled_admissible (hy : ‖y‖ = 1) (ht : 0 < t) (ht' : t < 1/2) :
    Gap.Free.Motion.Admissible p₀ (dilation t • ![t • y,(2:ℝ) • y]) := by
  have h : t < 2 := by linarith
  rw [scaled y h,moved]
  have hp := mul_pos ht (dilation_pos h)
  refine admissible hy hp ?_ (by linarith)
  rw [dilation,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr h)]
  linarith

end Ray

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
