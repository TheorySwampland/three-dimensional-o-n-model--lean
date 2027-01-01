module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Tail
import Mathlib.Tactic.Linarith

/-! One intermediate cube contains both origins and the full
support of the input after the child translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset Reference UniqueCFT.Report Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update (Layers posterior)
open Actual.Update.Ring (input input_two input_le span span_pos moment_iff Step start)
open Actual.Update.Dual (reading reading_apply Priced)
open Reverse (normAt normAt_nonneg normAt_mono lift mass)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m N n s l r a d k M : ℕ} {u v : Site}
    {H : Layers A} {δ D c C ρ B : ℝ} {ν : ProbabilityMeasure Ω}

def size (m d l M : ℕ) := span d * (4*l + combine l m + M)

theorem geometry (m d l : ℕ) (hn : n ≤ M) :
    let s := size m d l M
    M ≤ s ∧ l+s ≤ 2*s ∧ 4*l ≤ Update.Ring.start d s ∧
    span d*(combine l m+n) ≤ s ∧ combine l m+n ≤ s ∧ span d*n ≤ s := by
  intro s
  have ht : 4*l + combine l m + M ≤ s := Nat.le_mul_of_pos_left _ (span_pos d)
  refine ⟨by omega,by omega,?_,?_,by omega,?_⟩
  · apply (Nat.le_div_iff_mul_le (span_pos d)).mpr
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem center (m : ℕ) (hu : u ∈ box l) : width m • u ∈ box (combine l m) := by
  have hp : (0:Site) ∈ box (combine 0 m) := by
    rw [Critical.mem_box_norm,norm_zero]
    exact Nat.cast_nonneg _
  have he := block_place (move_inside hu (le_refl (l+0))) m ((mem_move _ _).mpr hp)
  simpa only [add_zero,Nat.add_zero] using he

theorem range_move (m n : ℕ) (hu : u ∈ box l) :
    τ (width m • u) (box n) ⊆ box (combine l m+n) :=
  move_inside (center m hu) le_rfl

theorem roll {X Y Z W c₀ c₁ C₀ C₁ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (hC' : 0 ≤ C₁) (hc : 0 < c) (hc' : 0 < c₀) (hc'' : 0 < c₁)
    (hs : M ≤ s)
    (h₁ : |X-Y| ≤ B*(C₀*exp (-(c₀*((2*s:ℕ):ℝ)))))
    (h₂ : |Y-Z| ≤ B*(1+((2*s:ℕ):ℝ))^a*exp (-(c*s)))
    (h₃ : |Z-W| ≤ B*(1+((2*s:ℕ):ℝ))^a*(C₁*exp (-(c₁*M)))) :
    |X-W| ≤ B*(1+((2*s:ℕ):ℝ))^a*((C₀+1+C₁)*exp (-(min c (min c₀ c₁)*M))) := by
  let e := min c (min c₀ c₁)
  have he : 0 < e := lt_min hc (lt_min hc' hc'')
  have hu {v : ℝ} {i : ℕ} (hv : e ≤ v) (hi : M ≤ i) :
      exp (-(v*i)) ≤ exp (-(e*M)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul hv (Nat.cast_le.mpr hi)
      (Nat.cast_nonneg _) (he.le.trans hv)))
  refine (abs_sub_le X Y W).trans ((add_le_add h₁
    ((abs_sub_le Y Z W).trans (add_le_add h₂ h₃))).trans ?_)
  conv_rhs => rw [add_mul,add_mul,mul_add,mul_add _ (C₀*_),one_mul,add_assoc]
  refine add_le_add (mul_le_mul (le_mul_of_one_le_right hB
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    (mul_le_mul_of_nonneg_left (hu ((min_le_right ..).trans (min_le_left ..)) (by omega)) hC)
      (by positivity) (by positivity)) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (hu (min_le_left ..) hs) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hu ((min_le_right ..).trans (min_le_right ..)) le_rfl) hC') (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
