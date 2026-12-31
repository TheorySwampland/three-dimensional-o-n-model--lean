module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A single pair of physical windows has positive leading coefficient.
The inner dipole may be held in one prescribed orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open NonGaussian (betaChi twoPoint)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel Growth)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open scoped Topology InnerProductSpace
open Dose.Recovery (candidate)
open Bond.Stationary (spinLaw)
open Infrared (Dipole dipoleCov covariance)
open Infrared.Correlation (Windows remainder)
open Reheat.Reconstruction

private theorem leading {s : ℕ → ℝ} {e a x D : ℝ}
    (hr : Moment.Regular (remainder s e a x) D) (ha : e < a) :
    Tendsto (fun k : ℕ => ((2:ℝ)^k)^e * s k) atTop (𝓝 x) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).mul_const D
  rw [zero_mul] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht)
  intro k
  have hp : 0 < (2:ℝ)^k := by positivity
  have hb : |remainder s e a x k| ≤ D := hr.1.all k 0 0
  have he : ((2:ℝ)^k)^e * s k - x =
      ((2:ℝ)^k)^(-(a-e)) * remainder s e a x k := by
    rw [remainder,Moment.weight,Moment.weight,← mul_div_assoc,mul_sub,← mul_assoc,
      ← Real.rpow_add hp,show -(a-e) + -e = -a by ring,
      show -(a-e) = e + -a by ring,Real.rpow_add hp]
    field_simp
  rw [Real.dist_eq,he,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le _)

private theorem eventually_large {s : ℕ → ℝ} {e b x : ℝ} (he : e ≤ b) (hx : 0 < x)
    (hl : Tendsto (fun k : ℕ => ((2:ℝ)^k)^e * s k) atTop (𝓝 x)) :
    ∃ c > (0:ℝ), ∀ᶠ k : ℕ in atTop, c ≤ ((2:ℝ)^k)^b * s k := by
  refine ⟨x/2,half_pos hx,?_⟩
  filter_upwards [hl.eventually_const_lt (half_lt_self hx)] with k hk
  have hk' : 0 < ((2:ℝ)^k)^e * s k := (half_pos hx).trans hk
  have hs := pos_of_mul_pos_right hk' (Real.rpow_nonneg (by positivity) _)
  exact hk.le.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) he) hs.le)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ primaryLaws ν S f) {A H : Dipole} (hw : Windows A H)
include hν hS hf hQ hw

theorem single_limit :
    ∃ c > (0:ℝ), Tendsto (fun j : ℕ => ((2:ℝ)^j)^(candidate f Q) *
      (((2:ℝ)^j)^(2*dimension f Q) * dipoleCov (spinLaw Q) H (A.scale (2^j)))) atTop (𝓝 c) := by
  obtain ⟨hP,ht,hl,hu,hc,hk,hbottom,_⟩ := row hν hS hf hQ
  have hg := Infrared.Sphere.geometry hS hP ht (by linarith only [hl]) hc
  obtain ⟨a,ha⟩ := Infrared.Correlation.heated hS hP ht hl hu.le hc hg
  obtain ⟨x,hx,hr⟩ := Infrared.Correlation.single_result hS hP ht hc ha hw
  have hh := leading hr ha.gap
  rw [hk,hbottom] at hh
  exact ⟨x,hx,hh⟩

theorem single_window :
    ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop, c ≤ ((2:ℝ)^j)^(11/4:ℝ) *
      (((2:ℝ)^j)^(2*dimension f Q) * dipoleCov (spinLaw Q) H (A.scale (2^j))) := by
  obtain ⟨x,hx,hl⟩ := single_limit hν hS hf hQ hw
  exact eventually_large (s := Infrared.Correlation.one (spinLaw Q) (dimension f Q) A H)
    (standard hν hS hf hQ).2.1.le hx hl

theorem window :
    ∃ c > (0:ℝ), ∀ᶠ j : ℕ in atTop, c ≤ ((2:ℝ)^j)^(11/4:ℝ) *
      covariance (spinLaw Q) (fun t => t^(-2*dimension f Q)) H A 1 (2^j) := by
  obtain ⟨hP,ht,hl,hu,hc,hk,hbottom,_⟩ := row hν hS hf hQ
  obtain ⟨α,hα,hh⟩ := Infrared.Correlation.endpoint hS hP ht hl hu.le hc
  obtain ⟨hx,hr⟩ := hh α ⟨hα,le_rfl⟩ hw
  have hm := Moment.leading_limit (Moment.radial_iff.mp hr) hα
  rw [hk,hbottom] at hm hx
  exact eventually_large (s := fun j : ℕ => covariance (spinLaw Q)
    (fun t => t^(-2*dimension f Q)) H A 1 (2^j)) (standard hν hS hf hQ).2.1.le hx hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
