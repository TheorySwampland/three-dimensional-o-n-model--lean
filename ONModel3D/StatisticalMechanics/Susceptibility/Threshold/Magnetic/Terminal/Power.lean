module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Propagation
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Local
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Wall

/-! The odd window has a uniform initial moment at order 128. Propagate
that norm with the magnetic weight and then pass to order six. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Scaling.Thermal
open Detect (Row)
open Detect.Displacement.Posterior (normMoment)
open Detect.Displacement.Report (wall)
open Heated.Rigid.Truncate (high high_pow high_wall high_nonneg)
open Synchronous (Reading)
open Direction (Signed WallPower)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r a : ℕ}

def OddBound (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ) (F : ℝ) :=
  ∀ (i : Fin 2) (a : ℕ), a ≤ n → Odd a → ∀ t : ℕ, r ≤ t →
    normMoment β t 6 (wall β t ((window ν r i)^a)) ≤ (F * Direction.weight ν false r t)^6

private theorem start (hν : Row β ν) (hr : 0 < r) (ha : a ≤ n) (i : Fin 2) :
    high β 128 ((window ν r i)^a) r ≤ (fee n 64)^(((128:ℕ):ℝ)⁻¹) := by
  have hu : (0:Site) ∈ box 0 := by simp [Critical.mem_box_norm]
  have h := Motion.shift_moment hν hr hu (by omega : r+0 ≤ 4*r) ha i 64
  rw [shift_zero] at h
  have hh := high_wall (β := β) (by decide : 0 < 128) hr (Motion.power_continuous ν r i a)
  rw [high_pow β (by decide : 0 < 128)] at hh
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hh.trans h) (by positivity)

theorem odd_bound [NonGaussian.IsBoundaryPhase β] (hν : Row β ν)
    (ha : Determinant.AxialPower β) (ho : WallPower β ν false) (n : ℕ) :
    ∃ F > (0:ℝ), ∀ᶠ r : ℕ in atTop, OddBound β ν n r F := by
  obtain ⟨C,hC,h⟩ := ho.propagate hν ha (le_refl 128)
  let B := (fee n 64)^(((128:ℕ):ℝ)⁻¹)
  have hB : 0 < B := Real.rpow_pos_of_pos (fee_pos n 64) _
  refine ⟨C * B, by positivity, ?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r hprop hr i a hae hao t ht
  let X : Reading := ⟨(window ν r i)^a, Motion.power_continuous ..⟩
  have hs : Signed false 0 X := ⟨Motion.power_odd ν r i hao, by simp⟩
  have hh := hprop 0 X hs (Motion.power_local ν r i a).depends t ht
  have he : high β 6 X t ≤ C * B * Direction.weight ν false r t := by
    refine (Smooth.high_mono (by decide : 0 < 6) (by decide : 6 ≤ 128)
      X.continuous).trans (hh.trans ?_)
    exact (mul_le_mul_of_nonneg_left (start hν hr hae i)
      (mul_nonneg hC.le (Direction.weight_nonneg ..))).trans_eq (mul_right_comm ..)
  have hm := pow_le_pow_left₀ (high_nonneg ..) he 6
  rw [high_pow β (by decide : 0 < 6)] at hm
  exact hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal
end
