module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weight
import Mathlib.Tactic.Linarith

/-! Pay both the raw opening and its half using the same angular weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

variable {α : ℝ}

theorem allowance (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hu : α < 1/64) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1/16 ∧ 0 ≤ C ∧
      ∀ p ∈ Ioc 0 (1/12:ℝ), ∀ x t : ℝ, exp x ≤ δ →
        Paid (entropy ν) α C p x id t ∧ Paid (entropy ν) α C p x (fun b => b/2) t := by
  obtain ⟨δ,C,hδ,hC,h⟩ := Side.bound hν ha hu
  have hl : Local (entropy ν) α δ C := h
  refine ⟨min δ (1/32),C,lt_min hδ (by norm_num),
    (min_le_right ..).trans_lt (by norm_num),hC,?_⟩
  intro p hp x t hx
  have hd := hx.trans (min_le_left _ _)
  have hx' := (hx.trans (min_le_right _ _)).trans (by norm_num : (1:ℝ)/32 ≤ 1)
  have hp' : p ≤ 1/2 := by linarith only [hp.2]
  refine ⟨hl.paid hν ha hC hp.1 hd hx' (fun _ h => ⟨h,le_rfl⟩) measurable_id
    (fun _ hθ => Weight.far_le hp.1 hp' (exp_pos x) hθ)
    (fun _ hθ => Weight.near_le hp.1 hp.2 (exp_pos x) hθ) t,?_⟩
  exact hl.paid hν ha hC hp.1 hd hx'
    (fun _ h => ⟨half_pos h,half_le_self h.le⟩) (measurable_id.div_const 2)
    (fun _ hθ => Weight.half_far_le hp.1 hp' (exp_pos x) hθ)
    (fun _ hθ => Weight.half_near_le hp.1 hp.2 (exp_pos x) hθ) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
