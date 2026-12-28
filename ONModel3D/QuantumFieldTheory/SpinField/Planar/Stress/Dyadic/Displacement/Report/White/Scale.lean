module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Decay of the squared susceptibility per lattice site
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

open Threshold (boxSum_pos boxSum_mono twoPoint_nonneg)

variable {η L e : ℝ} {R : ℕ}

def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) :=
  boxSum ν r ^ 2 / (r:ℝ)^3

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) :
    0 < unit ν r := div_pos (pow_pos (boxSum_pos hν _) _) (by positivity)

theorem unit_bound (hν : IsFreeBoundaryState betaChi ν)
    (hg : Charge.Regular (boxSum ν) (3/2+η) L R) (hr : 1 ≤ r) (hR : r ≤ R) :
    unit ν r ≤ L^2 * ((r:ℝ)/R)^(2*η) * unit ν R := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have he := pow_le_pow_left₀ (boxSum_pos hν _).le (hg r hr hR) 2
  have hx : (((r:ℝ)/R)^(3/2+η))^2 = ((r:ℝ)/R)^3 * ((r:ℝ)/R)^(2*η) := by
    rw [← Real.rpow_mul_natCast (by positivity), show (3/2+η)*((2:ℕ):ℝ)=3+2*η by
      push_cast; ring, Real.rpow_add (by positivity), show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [mul_pow,mul_pow,hx] at he
  refine (div_le_div_of_nonneg_right he (pow_nonneg hr'.le 3)).trans_eq ?_
  unfold unit
  field_simp

theorem unit_small (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (_hL : 0 < L)
    (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) (he : 0 < e) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ r R : ℕ, 1 ≤ r → K*r ≤ R → unit ν r ≤ e * unit ν R := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < 2*η)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (eventually_ge_atTop (L^2/e)))).exists
  change L^2/e ≤ (K:ℝ)^(2*η) at h
  refine ⟨K,hK,fun r R hr hR => ?_⟩
  have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < K)).trans hR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (r:ℝ)/R ≤ (K:ℝ)⁻¹ := by
    rw [div_le_iff₀ hR', le_inv_mul_iff₀ hk]
    exact_mod_cast hR
  refine (unit_bound hν (hg R) hr hrR).trans
    (mul_le_mul_of_nonneg_right ?_ (unit_pos hν (hr.trans hrR)).le)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ 2*η)) (sq_nonneg L)).trans ?_
  rw [Real.inv_rpow hk.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ he).mp h

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
