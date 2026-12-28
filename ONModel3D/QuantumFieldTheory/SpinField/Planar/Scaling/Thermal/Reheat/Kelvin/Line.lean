module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Permutation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FinCases

/-! Four points on a line test multiplicativity of the true axial
profile. Pairing their positive and negative charges in the two
possible ways gives two equal distances in each denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter NonGaussian QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Reheat.Reconstruction (ends)
open FirstZero.Ball (Away)

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C t r : ℝ}

def line (t : ℝ) : Config 2 (2+2) :=
  ![axisPoint 1,axisPoint (2+t),axisPoint (1+t),axisPoint 2]

def switch : Equiv.Perm (Fin (2+2)) := Equiv.swap 2 3

theorem labels : ends 2 ∘ switch = ends 2 := by
  funext i
  fin_cases i <;> rfl

theorem away_line (ht : 0 < t) : Away (line t) := by
  intro i
  fin_cases i
  · exact axis_ne one_pos
  · exact axis_ne (by positivity : 0 < 2+t)
  · exact axis_ne (by positivity : 0 < 1+t)
  exact axis_ne zero_lt_two

theorem injective_line (ht : 0 < t) (hne : t ≠ 1) : Function.Injective (line t) := by
  intro i j e
  have he := congrFun e 0
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [line,axisPoint] at he
  all_goals rcases hne.lt_or_gt with h | h <;> linarith

private theorem axis_pair (hS : IsRawField S) (hP : P ∈ family S)
    (hr : 0 < r) {x y : ℝ} (hxy : x ≠ y) :
    pair P (r • axisPoint x) (r • axisPoint y) = profile P (r * |x-y|) := by
  have hn : axisPoint x ≠ axisPoint y := fun e => hxy (by simpa [axisPoint] using congrFun e 0)
  have hx : axisPoint x - axisPoint y = axisPoint (x-y) := by
    funext i
    by_cases hi : i = 0 <;> simp [axisPoint,hi]
  have he : Interaction.radius (r • axisPoint (x-y)) = r * Interaction.radius (axisPoint (x-y)) :=
    Stress.Geometry.radius_smul hr.le _
  rw [pair_eq hS hP ((smul_right_injective _ hr.ne').ne hn),← smul_sub,hx,he]
  simp [Interaction.radius,axisPoint,Pi.single_apply,Real.sqrt_sq_eq_abs]

theorem direct (hS : IsRawField S) (hP : P ∈ family S) (ht : 0 < t) (hr : 0 < r) :
    product P (r • line t) = profile P (r*t) ^ 2 := by
  rw [product,Fin.prod_univ_two]
  change pair P (r • axisPoint 1) (r • axisPoint (1+t)) *
    pair P (r • axisPoint (2+t)) (r • axisPoint 2) = _
  rw [axis_pair hS hP hr (by linarith : (1:ℝ) ≠ 1+t),
    axis_pair hS hP hr (by linarith : 2+t ≠ 2),
    show 1-(1+t) = -t by ring,abs_neg,show 2+t-2=t by ring,abs_of_pos ht,sq]

theorem exchanged (hS : IsRawField S) (hP : P ∈ family S) (t : ℝ) (hr : 0 < r) :
    product P (r • (line t ∘ switch)) = profile P r ^ 2 := by
  rw [product,Fin.prod_univ_two]
  change pair P (r • axisPoint 1) (r • axisPoint 2) *
    pair P (r • axisPoint (2+t)) (r • axisPoint (1+t)) = _
  rw [axis_pair hS hP hr (by norm_num : (1:ℝ) ≠ 2),
    axis_pair hS hP hr (by linarith : 2+t ≠ 1+t),show 2+t-(1+t)=1 by ring]
  norm_num [sq]

theorem Stable.multiplicative (h : Stable P 2 r) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) (hr : 0 < r) (ht : 0 < t) :
    profile P (r*t) = profile P r * profile P t := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive
  have hu : profile P 1 = 1 := by
    obtain ⟨_,_,_,ha⟩ := hP
    exact ha.profile_one hS hg hη hc
  by_cases hne : t = 1
  · rw [hne,hu,mul_one,mul_one]
  have h₁ := direct hS hP ht one_pos
  rw [one_smul,one_mul] at h₁
  have h₂ := exchanged hS hP t one_pos
  rw [one_smul,hu,one_pow] at h₂
  have he := h.cross hS hg hη hc hC hP (by decide) hr labels
    (injective_line ht hne) (away_line ht)
  rw [direct hS hP ht hr,exchanged hS hP t hr,h₁,h₂,mul_one,mul_comm (profile P t ^ 2),← mul_pow] at he
  exact (sq_eq_sq₀ (hp _ (mul_pos hr ht)).le (mul_pos (hp _ hr) (hp _ ht)).le).mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
