module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Allowance
import Mathlib.Tactic.Linarith

/-! Uniform angular transport up to the measured unit-arm charge. The work term and the positive angular remainder are both retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Window.Pulse

variable {α : ℝ}

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hu : α < 1/64) :
    ∃ δ C K : ℝ, 0 < δ ∧ δ < 1/16 ∧ 0 < C ∧ 0 ≤ K ∧
      ∀ p ∈ Ioc 0 (1/12:ℝ), ∀ x t : ℝ, exp x ≤ δ →
        π * (smooth α (signal (entropy ν) (mask C p (exp x))) t -
          smooth α (pairLog (entropy ν)) t) +
          π * smooth α (fun u => mix p (fun b => work (entropy ν) b u) x) t +
          p * smooth α (signal (entropy ν) (cap p (exp x))) t -
          K * (exp x)^(1/8:ℝ) * (1 + smooth α (Tube.arm (entropy ν) 1) t) ≤
        smooth α (driver (entropy ν) p x) t -
          1/128 * smooth α (fun u => angleRate (entropy ν) p (u,x)) t := by
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := allowance hν ha hu
  obtain ⟨D,hD,hd⟩ := strip_bound hν ha
  refine ⟨δ,50000*C+1,π*(D+40*C),hδ,hδ',by positivity,by positivity,?_⟩
  intro p hp x t hx
  obtain ⟨hf,hh⟩ := h _ hp x t hx
  have hx' := hx.trans_lt hδ'
  have hp' : p ≤ 1/2 := by linarith only [hp.2]
  have he : exp x ≤ 1 := by linarith only [hx']
  rw [(mask_expand hν ha (exp_pos x) _ p t).2]
  exact prices hp.1 (hp'.trans (by norm_num)) (exp_pos x) he hC hD (hd t)
    (arm_nonneg hν ha t) (cap_nonneg hν ha p x t) hf.2 hh.2
    (smooth_driver hν ha hp.1 hx'.le hf) (smooth_angle hν ha hp.1 hp' hx' hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
