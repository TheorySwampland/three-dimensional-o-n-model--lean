module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Frame

/-! A normalized terminal vector fixes the ratio two for both the
ground state and its inversion. The remaining ratio three is a
two-step reading on the same physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter Real
open Selection.Threshold (Fiber)
open Mixing (RegularHeat multiplier)
open Delete.Exterior (Motion System)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : P.E} {χ : P.Charge}
  {d t b : ℝ} {J : ℕ} {D : P.E →L[ℝ] P.E}

omit [CompleteSpace P.E] in
theorem output (hu : terminal χ D = P.ground χ) :
    D (P.ground χ) = (2:ℝ)^(-P.bottom χ) • P.ground χ := by
  have he := congrArg (fun z => (2:ℝ)^(-P.bottom χ) • z) hu
  simpa only [terminal,smul_smul,← rpow_add (by norm_num : (0:ℝ)<2),
    neg_add_cancel,rpow_zero,one_smul] using he

theorem inverted (hu : terminal χ (G.terminal 1) = P.ground χ) :
    G.H (G.J (P.ground χ)) = (2:ℝ)^(-P.bottom χ) • G.L 2 (G.J (P.ground χ)) := by
  have he := congrArg (fun z => G.L 2 (G.J z)) (output hu)
  simp only [Motion.terminal,ContinuousLinearMap.comp_apply,mul_one,
    G.reflect _ (by norm_num : (0:ℝ)<2),G.twice,map_smul] at he
  rwa [G.product _ (by norm_num) _ (by norm_num),mul_inv_cancel₀ (by norm_num),G.identity] at he

variable (h : System A G N J b) (hn : Tendsto N l atTop)
include h hn

theorem direct (hu : terminal χ (G.terminal 1) = P.ground χ) :
    G.H (P.ground χ) = (2:ℝ)^(-P.bottom χ) • G.L 2 (P.ground χ) := by
  have he := radial h hn one_pos (P.eigen χ)
  rw [one,map_smul,← shift G (by norm_num : (0:ℝ)<2) one_pos,output hu,map_smul,
    map_smul,multiplier,pow_one] at he
  exact smul_right_injective _ (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne' he

variable (hh : RegularHeat P)
include hh

theorem two (h₂ : G.H x = (2:ℝ)^(-d) • G.L 2 x) : Meet G d x 1 2 := by
  rw [← one_add_one_eq_two]
  apply earlier h hn hh one_pos one_pos
  rw [one,G.one,map_smul,h₂,one_add_one_eq_two,Motion.orbit,
    Real.mul_rpow (by norm_num) (by norm_num),smul_smul]

theorem three (h₃ : G.H (G.H x) = (3:ℝ)^(-d) • G.L 3 x) : Meet G d x 1 3 := by
  rw [show (3:ℝ) = 1+2 by norm_num]
  apply earlier h hn hh one_pos (by norm_num)
  have hu (y : P.E) : step G 2 y = G.H (G.H y) := by
    rw [← one_add_one_eq_two,add h hn hh one_pos one_pos,one,one]
  rw [hu,G.one,map_smul,map_smul,h₃,show (1:ℝ)+2 = 3 by norm_num,Motion.orbit,
    Real.mul_rpow (by norm_num) (by norm_num),smul_smul]

theorem forward (hu : terminal χ (G.terminal 1) = P.ground χ)
    (h₃ : G.H (G.H (G.J (P.ground χ))) =
      (3:ℝ)^(-P.bottom χ) • G.L 3 (G.J (P.ground χ))) :
    G.Forward (P.bottom χ) (P.ground χ) := by
  intro a ha
  rw [← one]
  exact advance h hn hh (two h hn hh (inverted hu)) (three h hn hh h₃) ha one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
