module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pay one arm by the original variance probe at the actual spacing.
The floor of the small radius incurs only a fixed volume ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical MeasureTheory Filter NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Rigid (Measured)
open NonGaussian.Threshold (twoPoint_nonneg twoPoint_neg)
open Stress.Fixed.Shell
open QFTInfra.Foundation
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.Germ
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {s : ℕ}

open Thermal.Dose (arm)
open Stress.Fixed.Construction

private theorem mass_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q) :
    ∃ A > (0:ℝ), ∀ᶠ i in atTop,
      (probeUnit ν S f (reciprocal (u i) (h.pos i))).val^2 *
        (boxSum ν (u i/4096) / ((u i/4096:ℕ):ℝ)^3) ≤ A := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr (hg.unit hν hS hf h.cluster))
  obtain ⟨D,hD,hd⟩ := moment hν hS hf hw h hh one_pos
  refine ⟨8192^3 * D / (gain Q)^2,by positivity,?_⟩
  filter_upwards [hd 0,h.strict.tendsto_atTop.eventually_ge_atTop 4096] with i hi hn
  let n := u i
  let k := n/4096
  let a := reciprocal (u i) (h.pos i)
  let b := (probeUnit ν S f a).val
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (h.pos i)
  have hk : 0 < k := by unfold k n;omega
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have he : (n:ℝ) ≤ 8192 * k := by
    exact_mod_cast (show n ≤ 8192*k by unfold k n;omega)
  specialize hi 0
  simp only [clock,Thermal.Infrared.Correlation.tick,pow_zero,inv_one,Real.one_rpow,
    one_mul,mul_one,div_one,reciprocal,div_inv_eq_mul,Nat.ceil_natCast,zero_sub,twoPoint_neg hν] at hi
  have ht : ((n:ℝ)⁻¹)^3 * ((gain Q*b)^2 * boxSum ν k) ≤ D := by
    refine le_trans ?_ hi
    rw [boxSum,Finset.mul_sum,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show box k ⊆ box n from fun _ hx => mem_box_norm.mpr
        ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr (Nat.div_le_self ..)))) ?_) ?_
    · intro x _ _
      exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (twoPoint_nonneg hν _))
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    let v := (gain Q*b)^2 * twoPoint ν x
    have hv : 0 ≤ v := mul_nonneg (sq_nonneg _) (twoPoint_nonneg hν _)
    rw [← sq]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (Real.self_le_rpow_of_one_le (le_add_of_nonneg_right hv) (by norm_num : (1:ℝ) ≤ 4/3))
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at ht
  have hb := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le he 3) hD.le)
  change b^2 * (boxSum ν k / (k:ℝ)^3) ≤ _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (gain Q*b)^2 * boxSum ν k := by ring
    _ ≤ _ := (ht.trans hb).trans_eq (by ring)

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      (probeUnit ν S f (reciprocal (u i) (h.pos i))).val^2 *
        arm betaChi (box (u i/4096-1)) 0 ^ 2 ≤ C := by
  obtain ⟨A,hA,ha⟩ := mass_bound hν hS hf hw h
  obtain ⟨C,hC,hc⟩ := WallGate.cost_inner Current.bounded_twist
  have hb := Arm.bound hν hC (eventually_atTop.mpr ⟨2,hc⟩)
  have ht : Tendsto (fun i => u i/4096) atTop atTop :=
    tendsto_atTop.mpr fun n => (h.strict.tendsto_atTop.eventually_ge_atTop (4096*n)).mono
      fun i hi => by omega
  refine ⟨(32*C)^2 * A, by positivity,?_⟩
  filter_upwards [ha,ht.eventually hb] with i hi hj
  have h₀ : 0 ≤ arm betaChi (box (u i/4096-1)) 0 :=
    Thermal.Dose.arm_nonneg NonGaussian.Threshold.betaChi_pos.le (mem_box_norm.mpr (by simp))
  have ht' := pow_le_pow_left₀ h₀ hj 2
  rw [mul_pow,Real.sq_sqrt (div_nonneg (Threshold.boxSum_pos hν _).le (by positivity))] at ht'
  refine (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
