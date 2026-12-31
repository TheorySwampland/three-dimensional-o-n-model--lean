module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Finite sets of retained nearest-neighbour bonds. The free-state
response is obtained by first integrating the actual finite-volume
derivative and then taking the limit with the retained set fixed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open MeasureTheory Set PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

variable {X : Reading} {a b β : ℝ}

private theorem response_eq (B : Finset LatticeBond) (p : XY.Charge Site) (b u : ℝ) :
    Heat.Lattice.response B p b 1 u = raw (cosine p) (b-u) B := by
  rw [Heat.Lattice.response, Heat.Lattice.block, mul_one, raw, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : bondValue 2 e.val = cosine (Separation.bond B e) := by
    ext σ
    rw [bondValue_apply, XY.inner_eq]
    rfl
  rw [one_mul, he, cov_cosine]
  rfl

theorem raw_nonneg (hX : IsTest X) (hβ : 0 ≤ β) (B : Finset LatticeBond) :
    0 ≤ raw X β B := by
  induction hX with
  | zero => simp [raw, cov]
  | add _ _ ih ij => rw [raw_add]; exact add_nonneg ih ij
  | smul hc _ ih => rw [raw_smul]; exact mul_nonneg hc ih
  | cosine p =>
    have h := Heat.Lattice.nonneg B p (β := β) (u := 0) zero_le_one (by simpa using hβ)
    rwa [response_eq, sub_zero] at h

private theorem retained_cosine (p : XY.Charge Site) (ha : 0 ≤ a) (hab : a ≤ b)
    (B : Finset LatticeBond) :
    IntervalIntegrable (fun β => raw (cosine p) β B) volume a b ∧
      (∫ β in a..b, raw (cosine p) β B) ≤ mean (cosine p) b - mean (cosine p) a := by
  have h : (b-a)*1 ≤ b := by simpa using sub_le_self b ha
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hab)).mpr
    (Heat.Lattice.integrable B p zero_le_one h)
  have hu := Heat.Lattice.retained B p (sub_nonneg.mpr hab) zero_le_one h
  constructor
  · simpa only [response_eq, sub_sub_cancel, sub_zero] using (hi.comp_sub_left b).symm
  · simp only [response_eq, mul_one, sub_sub_cancel] at hu
    rw [intervalIntegral.integral_comp_sub_left (fun β => raw (cosine p) β B) b,
      sub_sub_cancel, sub_zero] at hu
    exact hu

/-- No derivative of the infinite-volume mean is assumed. -/
theorem retained (hX : IsTest X) (ha : 0 ≤ a) (hab : a ≤ b) (B : Finset LatticeBond) :
    IntervalIntegrable (fun β => raw X β B) volume a b ∧
      (∫ β in a..b, raw X β B) ≤ mean X b - mean X a := by
  induction hX with
  | zero => simp [mean, raw, cov]
  | add _ _ ih ij =>
    simp only [raw_add, mean, map_add]
    refine ⟨ih.1.add ij.1, ?_⟩
    rw [intervalIntegral.integral_add ih.1 ij.1, add_sub_add_comm]
    exact add_le_add ih.2 ij.2
  | smul hc _ ih =>
    simp only [raw_smul, mean, map_smul, smul_eq_mul]
    refine ⟨ih.1.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left ih.2 hc
  | cosine p => exact retained_cosine p ha hab B

theorem mean_mono (hX : IsTest X) (ha : 0 ≤ a) (hab : a ≤ b) : mean X a ≤ mean X b := by
  simpa [raw, sub_nonneg] using (retained hX ha hab ∅).2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
