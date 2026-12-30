module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Fraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The error in replacing the sensor by one spin is a convex
combination of actual spin displacement errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian Set Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Observation.Estimate.Single (spin)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg)

variable {ν : State} {u t : ℝ} {F : Frame} {x : Point 2} {D : Finset Site}

theorem Rate.inner_leg (T : Rate ν) (ht : 0 ≤ t) (hu : u ∈ Ioc (0:ℝ) 1)
    (hm : 128 ≤ u*exp t) :
    leg ν (Count.inner (exp t) u) / amp ν t ≤ T.K * 64^(3/4:ℝ) * u^(-(3/4:ℝ)) := by
  have hp := hu.1
  have h : u/64 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith only [hu.2]⟩
  have he : (u/64)^(-T.β) ≤ 64^(3/4:ℝ)*u^(-(3/4:ℝ)) := by
    refine (rpow_le_rpow_of_exponent_ge h.1 h.2 (neg_le_neg T.power.2.le)).trans_eq ?_
    rw [div_rpow hp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 64),div_inv_eq_mul,mul_comm]
  rw [div_le_iff₀ (amp_pos ..)]
  refine (T.magnetic t ht _ h (by linarith only [hm])).trans ?_
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg T.positive.le (amp_pos ..).le)).trans_eq
    (by ring)

namespace Frame

def bare (F : Frame) : Observable := (amp F.ν F.t)⁻¹ • spin 0

theorem bare_bounded (F : Frame) : IsBoundedObservable F.bare :=
  (coordinate_bounded 0 0).smul _

theorem bare_support (F : Frame) (n : ℕ) : DependsOn F.bare (box n : Set Site) :=
  fun _ _ h => congrArg ((amp F.ν F.t)⁻¹ • ·)
    ((Selection.Observation.Estimate.Single.spin_local n).support 0 h)

theorem point_difference (hρ : 0 < F.ρ) (hd : F.Covers x D) :
    F.point x - F.bare = (amp F.ν F.t)⁻¹ •
      ∑ z ∈ D, F.fraction x z • (shift z (spin 0)-spin 0) := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,fraction_sum hρ hd,one_smul]
  rw [bare]
  refine congrArg (· - _) ?_
  funext σ
  rw [point_sum hρ hd,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : shift z (spin 0) σ = (σ z).val 0 := by
    change (σ (z+0)).val 0 = _
    rw [add_zero]
  rw [Pi.smul_apply,smul_eq_mul,he,div_eq_mul_inv]
  ring

theorem point_gap (hρ : 0 < F.ρ) (hd : F.Covers x D) {n : ℕ} {K : ℝ}
    (he : ∀ z ∈ D, prediction (shift z (spin 0)-spin 0) n ≤ K) :
    prediction (F.point x - F.bare) n ≤ K / amp F.ν F.t := by
  let g := fun z => F.fraction x z • (shift z (spin 0)-spin 0)
  have h₀ : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have hg (z : Site) : IsBoundedObservable (g z) :=
    ((h₀.translate z).sub h₀).smul _
  rw [point_difference hρ hd,prediction_smul,abs_of_pos (inv_pos.mpr (amp_pos ..)),div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((prediction_finsetSum_le n g hg D).trans ?_)
    (inv_nonneg.mpr (amp_pos ..).le)
  calc
    _ ≤ ∑ z ∈ D, F.fraction x z * K := by
      refine Finset.sum_le_sum fun z hz => ?_
      unfold g
      rw [prediction_smul,abs_of_nonneg (fraction_mem hρ x z).1]
      exact mul_le_mul_of_nonneg_left (he z hz) (fraction_mem hρ x z).1
    _ = K := by rw [← Finset.sum_mul,fraction_sum hρ hd,one_mul]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
