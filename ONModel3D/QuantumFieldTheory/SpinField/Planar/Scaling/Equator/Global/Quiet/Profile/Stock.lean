module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Floor.Stock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Successive shells on a range of widths. Each width of the range
carries one annulus with the common ceiling, and the ceiling falls
below a given field once the width exceeds a fixed multiple of the
width that sets the unit of the field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory Filter
open StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap
open Sphere.Barrier.Shell (Stock Supply)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε K L δ : ℝ} {N R n q r : ℕ}

theorem unit_mul_le (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hr : q*N ≤ r) :
    (q : ℝ) * Report.unit ν N ≤ Report.unit ν r := by
  have hsub : N ≤ r := (Nat.le_mul_of_pos_left _ hq).trans hr
  apply le_of_sq_le_sq _ (show 0 ≤ Report.unit ν r from Real.sqrt_nonneg _)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (q : ℝ)^2 * (N : ℝ)^3 ≤ (r : ℝ)^3 := by
    calc
      _ ≤ (q : ℝ)^3 * (N : ℝ)^3 := by
        rw [pow_succ (q : ℝ) 2]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hq') (by positivity)
      _ = ((q : ℝ) * (N : ℝ))^3 := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
  have hu (t : ℕ) : (Report.unit ν t)^2 = (t:ℝ)^3 * boxSum ν t :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Threshold.boxSum_pos hν t).le)
  rw [mul_pow, hu N, hu r, ← mul_assoc]
  exact mul_le_mul hpow (Threshold.boxSum_mono hν hsub) (Threshold.boxSum_pos hν N).le
    (by positivity)

/-- The ceiling at all widths beyond q N is a small part of the inverse unit at N. -/
theorem ceiling_le (hν : IsFreeBoundaryState betaChi ν) (hN : 0 < N) (hK : 0 < K) (hq : 0 < q)
    (h : K * (Report.unit ν N)⁻¹ ≤ q * δ) (hr : q*N ≤ r) : K / Report.unit ν r ≤ δ := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hu := Report.unit_pos hν hN
  refine (div_le_div_of_nonneg_left hK.le (mul_pos hq' hu) (unit_mul_le hν hq hr)).trans ?_
  rw [div_le_iff₀ (mul_pos hq' hu)]
  rw [← div_eq_mul_inv,div_le_iff₀ hu] at h
  linarith only [h]

theorem stock (hg : ∀ r, R ≤ r → r ≤ 1024^n*R → Good ν ε K r)
    (hb : ∀ r, R ≤ r → K / Report.unit ν r ≤ δ) :
    ∀ᶠ Ω : Finset Site in atTop, Stock ν K (1+ε) δ Ω R n := by
  induction n generalizing R with
  | zero => exact .of_forall fun _ => trivial
  | succ n ih =>
    have hp : 1 ≤ 1024^n := Nat.one_le_pow _ _ (by decide)
    have hs (r : ℕ) (h₁ : R ≤ r) (h₂ : r ≤ 1024*R) :
        ∀ᶠ Ω : Finset Site in atTop, Supply ν K (1+ε) δ Ω r := by
      obtain ⟨w,hw,ha⟩ := hg r h₁ (h₂.trans (Nat.mul_le_mul_right R (by
        rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by omega))))
      filter_upwards [eventually_ge_atTop (Pressure.volume r)] with Ω hΩ
      exact ⟨hΩ,w,⟨hw,ha⟩,fun x => (hw.2.2 x).trans (hb r h₁)⟩
    have ht := ih (R := 1024*R) (fun r h₁ h₂ => hg r (by omega) (h₂.trans_eq (by ring)))
      (fun r h => hb r (by omega))
    filter_upwards [hs R le_rfl (by omega),hs (64*R) (by omega) (by omega),ht] with Ω h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
