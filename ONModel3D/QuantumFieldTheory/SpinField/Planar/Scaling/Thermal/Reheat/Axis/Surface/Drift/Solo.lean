module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Allowance
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo

/-! A single set of strip and aperture constants works for every thermal row in the drift comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

variable {α : ℝ}

theorem allowance (hI : Input) (ha : 0 < α) (hu : α < 1/64) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1/16 ∧ 0 ≤ C ∧
      ∀ τ : Length.Band, ∀ p ∈ Ioc 0 (1/12:ℝ), ∀ x t : ℝ, exp x ≤ δ →
        Paid (Surface.entropy τ) α C p x id t ∧ Paid (Surface.entropy τ) α C p x (fun b => b/2) t := by
  obtain ⟨δ,C,hδ,hC,h⟩ := Drift.Solo.Side.bound hI ha hu
  refine ⟨min δ (1/32),C,lt_min hδ (by norm_num),
    (min_le_right ..).trans_lt (by norm_num),hC,?_⟩
  intro τ p hp x t hx
  have hl : Local (Surface.entropy τ) α δ C := h τ
  have hd := hx.trans (min_le_left _ _)
  have hx' := (hx.trans (min_le_right _ _)).trans (by norm_num : (1:ℝ)/32 ≤ 1)
  have hp' : p ≤ 1/2 := by linarith only [hp.2]
  refine ⟨Drift.Solo.Local.paid hI τ hl ha hC hp.1 hd hx' (fun _ h => ⟨h,le_rfl⟩) measurable_id
    (fun _ hθ => Weight.far_le hp.1 hp' (exp_pos x) hθ)
    (fun _ hθ => Weight.near_le hp.1 hp.2 (exp_pos x) hθ) t,?_⟩
  exact Drift.Solo.Local.paid hI τ hl ha hC hp.1 hd hx'
    (fun _ h => ⟨half_pos h,half_le_self h.le⟩) (measurable_id.div_const 2)
    (fun _ hθ => Weight.half_far_le hp.1 hp' (exp_pos x) hθ)
    (fun _ hθ => Weight.half_near_le hp.1 hp.2 (exp_pos x) hθ) t

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Equator.Window.Pulse

variable {α : ℝ}

theorem estimate (hI : Input) (ha : 0 < α) (hu : α < 1/64) :
    ∃ δ C K : ℝ, 0 < δ ∧ δ < 1/16 ∧ 0 < C ∧ 0 ≤ K ∧
      ∀ τ : Length.Band, ∀ p ∈ Ioc 0 (1/12:ℝ), ∀ x t : ℝ, exp x ≤ δ →
        π * (smooth α (signal (Surface.entropy τ) (mask C p (exp x))) t -
          smooth α (pairLog (Surface.entropy τ)) t) +
          π * smooth α (fun u => mix p (fun b => work (Surface.entropy τ) b u) x) t +
          p * smooth α (signal (Surface.entropy τ) (cap p (exp x))) t -
          K * (exp x)^(1/8:ℝ) * (1 + smooth α (Tube.arm (Surface.entropy τ) 1) t) ≤
        smooth α (driver (Surface.entropy τ) p x) t -
          1/128 * smooth α (fun u => angleRate (Surface.entropy τ) p (u,x)) t := by
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := allowance hI ha hu
  obtain ⟨D,hD,hd⟩ := strip_bound hI ha
  refine ⟨δ,50000*C+1,π*(D+40*C),hδ,hδ',by positivity,by positivity,?_⟩
  intro τ p hp x t hx
  obtain ⟨hf,hh⟩ := h τ _ hp x t hx
  have hx' := hx.trans_lt hδ'
  have hp' : p ≤ 1/2 := by linarith only [hp.2]
  have he : exp x ≤ 1 := by linarith only [hx']
  rw [(mask_expand hI τ ha (exp_pos x) _ p t).2]
  exact prices hp.1 (hp'.trans (by norm_num)) (exp_pos x) he hC hD (hd τ t)
    (arm_nonneg hI τ ha t) (cap_nonneg hI τ ha p x t) hf.2 hh.2
    (smooth_driver hI τ ha hp.1 hx'.le hf) (smooth_angle hI τ ha hp.1 hp' hx' hh)

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {α : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop

theorem bound (hI : Input) (ha : 0 < α) (hu : α < 1/64) :
    ∃ δ C K : ℝ, 0 < δ ∧ δ < 1/16 ∧ 0 < C ∧ 0 < K ∧
      ∀ τ : Length.Band, ∀ p ∈ Ioc 0 (1/12:ℝ), ∀ x t : ℝ, exp x ≤ δ →
        π * (smooth α (signal (Surface.entropy τ) (mask C p (exp x))) t -
          smooth α (pairLog (Surface.entropy τ)) t) +
          π * smooth α (fun u => mix p (fun b => work (Surface.entropy τ) b u) x) t +
          p * smooth α (signal (Surface.entropy τ) (cap p (exp x))) t -
          K * (exp x)^(1/8:ℝ) ≤
        smooth α (driver (Surface.entropy τ) p x) t -
          1/128 * smooth α (fun u => angleRate (Surface.entropy τ) p (u,x)) t := by
  obtain ⟨δ,C,K,hδ,hδ',hC,hK,h⟩ := estimate hI ha hu
  obtain ⟨B,hB,hb⟩ := hI.unit
  refine ⟨δ,C,K*(1+B)+1,hδ,hδ',hC,by positivity,?_⟩
  intro τ p hp x t hx
  refine (sub_le_sub le_rfl ?_).trans (h τ p hp x t hx)
  have he : 0 ≤ (exp x)^(1/8:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Drift.Prefix.smooth_bound_of hI τ ha (hb τ) t)) (mul_nonneg hK he)).trans ?_
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
end
