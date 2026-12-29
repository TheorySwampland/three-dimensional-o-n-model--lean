module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a single opening at both ports. The narrow straight-strip
bound pays the endpoint fees regardless of the extent of the ramp. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem allowance (hν : IsFreeBoundaryState betaChi ν) {α : ℝ}
    (hp : Rim.Rate.Power (Rim.G (Plane.entropy ν)) (1/8) α) :
    ∃ D : ℝ, 0 ≤ D ∧ Allowance (Plane.entropy ν) D := by
  obtain ⟨q₀,K,hq₀,hK,hp⟩ := hp
  let q := min q₀ (1/8000)
  have hq : 0 < q := lt_min hq₀ (by norm_num)
  have hu : q ≤ 1/8000 := min_le_right ..
  obtain ⟨D,hD,hd⟩ := Rim.wide hν hq hu
  have hb := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (mul_nonneg hK (Real.rpow_nonneg hq.le α))
  refine ⟨D + 2*(K*q^α),add_nonneg hD hb,?_⟩
  intro s L W a b A C T hs ha hc ht h
  have hr : 0 < Rim.ρ*s := by unfold Rim.ρ; exact mul_pos (by norm_num) h.pos
  have he := hp _ _ hr (mul_pos hq hr) (mul_le_mul_of_nonneg_right
    (show q ≤ q₀ from min_le_left ..) hr.le)
  rw [div_mul_eq_mul_div,one_mul,mul_div_cancel_right₀ _ hr.ne'] at he
  have hl : 1 ≤ L/s := (one_le_div h.pos).mpr hs
  have hh := hd s L h.pos hs ha hc ht (h.slit hq hu)
  refine hh.trans ?_
  rw [add_mul D]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left he zero_le_two).trans
    (le_mul_of_one_le_right hb (one_le_pow₀ hl))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
