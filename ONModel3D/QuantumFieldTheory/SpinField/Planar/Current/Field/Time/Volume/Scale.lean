module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Scale

/-! The two envelopes at an arbitrary intermediate scale.
The charge envelope loses at least one power as the scale grows.
Consequently the time unit costs at most two powers, even if the
intermediate scales have no prescribed history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos state_of_free dyadic_bounds free_at_chi)
open Qualification (amplitude amplitude_pos)
open NearLeg (width width_pos)
open Relative (duration)
open IntegerCharge.Growth.History (State mass smooth density charge loss)
open IntegerCharge.Growth
open Critical (slidingConstant)
open Scaling.Thermal.Length (X)

variable {ν : State} {ρ C p : ℝ} {j k : ℕ}

theorem density_decay (hν : IsFreeBoundaryState betaChi ν) (hρ : 1 ≤ ρ) (hjk : j ≤ k) :
    smooth (density ν) ρ k ≤ smooth (density ν) ρ j +
      Real.logb 2 slidingConstant - ((k:ℝ)-j) := by
  have hg : Budget.Growth (mass ν) (Real.logb 2 slidingConstant) :=
    (dyadic_bounds (state_of_free hν)).2
  refine History.smooth_le_iff.mpr fun i hi => ?_
  rcases le_total i j with h|h
  · have he := History.smooth_le_iff.mp
      (le_refl (smooth (density ν) ρ j)) i h
    have hw := mul_le_mul_of_nonneg_right hρ
      (sub_nonneg.mpr (Nat.cast_le.mpr hjk : (j:ℝ) ≤ k))
    linarith only [he,hw,hg.nonneg]
  have he := History.le_smooth (density ν) ρ j
  have hw := mul_le_mul_of_nonneg_right hρ
    (sub_nonneg.mpr (Nat.cast_le.mpr hi : (i:ℝ) ≤ k))
  unfold density at he ⊢
  linarith only [he,hw,hg h]

theorem width_decay (hν : IsFreeBoundaryState betaChi ν) (hρ : 1 ≤ ρ) (hr : ρ < 3) :
    ∃ D : ℝ, 0 < D ∧ ∀ j k : ℕ, j ≤ k →
      width ν ρ k ≤ D * ((2:ℝ)^j / 2^k) * width ν ρ j := by
  obtain ⟨A,_,ha⟩ := History.ratio hν (zero_le_one.trans hρ) hr
  let C := Real.logb 2 slidingConstant + A
  refine ⟨(2:ℝ)^C,by positivity,fun j k hjk => ?_⟩
  have hs := ha j k hjk
  unfold loss at hs
  rw [History.smooth_charge hν, History.smooth_charge hν] at hs
  have h₀ := width_pos hν ρ j
  have h₁ := width_pos hν ρ k
  apply (Real.logb_le_logb one_lt_two h₁ (by positivity)).mp
  rw [Real.logb_mul (by positivity) h₀.ne', Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div (by positivity) (by positivity),
    Budget.logb_two_pow, Budget.logb_two_pow]
  unfold C width
  linarith only [density_decay hν hρ hjk,hs]

theorem duration_decay (hν : IsFreeBoundaryState betaChi ν) (hρ : 1 ≤ ρ) (hr : ρ < 3) :
    ∃ D : ℝ, 0 < D ∧ ∀ j k : ℕ, j ≤ k →
      duration ν ρ k ≤ D * ((2:ℝ)^k / 2^j)^2 * duration ν ρ j := by
  obtain ⟨D,hD,hd⟩ := width_decay hν hρ hr
  refine ⟨D,hD,fun j k hjk => ?_⟩
  unfold duration
  exact (mul_le_mul_of_nonneg_left (hd j k hjk) (by positivity)).trans_eq (by field_simp)

theorem unit_le (ρ : ℝ) (j : ℕ) :
    unit (2^j) ≤ duration (XY.freeState betaChi) ρ j := by
  unfold unit duration width
  rw [Nat.cast_pow,Nat.cast_two]
  exact mul_le_mul_of_nonneg_left (Long.Range.self_le_dyadicWeight _ _ _) (by positivity)

theorem duration_le (h : Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) C (2^j)) :
    duration (XY.freeState betaChi) ρ j ≤ C * unit (2^j) := by
  have hh := (Long.Range.dyadicWeight_le_weight _ _ j).trans
    ((Long.Range.regular_iff_weight (by positivity)).mp h)
  unfold unit duration width
  rw [Nat.cast_pow,Nat.cast_two,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem transfer (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3) (hC : 0 < C) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ j, Charge.Regular (X betaChi) p C (2^j) →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) := by
  obtain ⟨F,hF,h⟩ := Scaling.Thermal.Length.Marked.Transfer.uniform
    (sub_pos.mpr hp) (by linarith only [hp']) (by linarith only [hρ] : 3-(p-1)<ρ) hr hC
  rw [show 1+(p-1) = p by ring] at h
  exact ⟨F,hF,h ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩⟩

/-- The smaller radius alone has to satisfy an ordinary history bound. -/
theorem unit_growth (hp : 1 < p) (hp' : p < 2) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ j k : ℕ, j ≤ k → Charge.Regular (X betaChi) p C (2^j) →
      unit (2^k) ≤ D * ((2:ℝ)^k/2^j)^2 * unit (2^j) := by
  obtain ⟨ρ,hρ,hr⟩ := exists_between (by linarith only [hp] : 4-p < 3)
  obtain ⟨F,hF,hf⟩ := transfer hp hp' hρ hr hC
  obtain ⟨D,hD,hd⟩ := duration_decay free_at_chi (by linarith only [hρ,hp'] : 1 ≤ ρ) hr
  refine ⟨D*F,mul_pos hD (zero_lt_one.trans_le hF),fun j k hjk hj => ?_⟩
  exact ((unit_le ρ k).trans (hd j k hjk)).trans
    ((mul_le_mul_of_nonneg_left (duration_le (hf j hj)) (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
