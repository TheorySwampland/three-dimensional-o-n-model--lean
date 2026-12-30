module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the mirror norm of odd tests to the closed wall, at distances below
a small part of the correlation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open Stress.Fixed.Construction.Displacement.Odd
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {r s : ℕ} {P : Parity} {A B q θ : ℝ}

theorem size_of_bound (hX : Test r X P) {M : ℝ} (h : ∀ σ, |X σ| ≤ M) :
    Odd.moment β r X ≤ M ^ 6 := by
  have hp (σ) : |X σ| ^ 6 ≤ M^6 := pow_le_pow_left₀ (abs_nonneg _) (h σ) _
  simpa only [Odd.moment,sixth,integral_const,probReal_univ,one_smul] using
    integral_mono ((bounded_pow hX.bounded 6).integrable (freeCube β (2*r)))
      (integrable_const _) hp

theorem prediction_of_bound (hr : 0 < r) (hX : IsBoundedObservable X) {M : ℝ}
    (h : ∀ σ, |X σ| ≤ M) : prediction β X r ≤ M := by
  refine (prediction_le_integral hr hX.1 (hX.integrable _)).trans ?_
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (hX.integrable (freeCube β r)).abs (integrable_const _) h

theorem wall_power (ht : Current.BoundedTwist) (hA : 0 < A) (hq : 0 ≤ q)
    (hc : Controlled θ A q P) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ X : Observable, Test r X P → ∀ M : ℝ, 0 < M → (∀ σ, |X σ| ≤ M) →
        ∀ L : ℕ, 2*r ≤ L → (L:ℝ) * Thermal.m β ≤ θ → prediction β X L ≤ bound B q r L M := by
  obtain ⟨F,hF,hf⟩ := Detect.transfer ht hq
  let G := F * ((2:ℝ)^q + A)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨(4:ℝ)^q + G,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with r hctrl hr β ν hν X hX M hM h L hL hm
  have hm₀ : 0 ≤ Thermal.m β := m_nonneg (Length.in_band hν.band)
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hx : 0 < ((r:ℝ)/L)^q := Real.rpow_pos_of_pos (by positivity) q
  have hsplit : bound ((4:ℝ)^q + G) q r L M =
      (4:ℝ)^q * ((r:ℝ)/L)^q * M + G * ((r:ℝ)/L)^q * M := by
    unfold bound
    ring
  rw [hsplit]
  by_cases hs : 2*(r+1) ≤ L
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    let Y := gibbsAverage β (box r) X
    have hY := wall_test (β := β) hX (Nat.succ_pos r) (Nat.le_succ r)
    have hYc : Continuous Y := continuous_gibbsAverage hX.bounded hX.support
    have hYb (σ) : |Y σ| ≤ M := Report.estimate (r+1) h σ
    have hu (t : ℕ) (h₁ : 2*(r+1) ≤ t) (h₂ : t ≤ L) :
        (t:ℝ)^q * mirror ν Y t ≤ A * (r:ℝ)^q * M := by
      have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
      have hb := hctrl β ν hν t (by omega)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hm₀).trans hm) X M hX hM
        (size_of_bound hX h)
      change (t:ℝ)^q * mirror ν (gibbsAverage β (box r) X) t ≤ _
      rw [mirror_resample hν (by omega : r < t) hX.bounded hX.support]
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      rw [bound,Real.div_rpow hr₀.le ht₀.le]
      have := Real.rpow_pos_of_pos ht₀ q
      field_simp
    have hb := hf β ν hν (r+1) L Y (A * (r:ℝ)^q * M) (Nat.succ_pos r) hs hYc hY.support
      (by positivity) hu
    have hp : prediction β Y L = prediction β X L :=
      prediction_resample hX.bounded (by omega : r < L)
    rw [hp] at hb
    have h₁ : prediction β Y (r+1) ≤ M := prediction_of_bound (Nat.succ_pos r) hY.bounded hYb
    have h₂ : (((r+1:ℕ):ℝ))^q ≤ (2:ℝ)^q * (r:ℝ)^q := by
      rw [← Real.mul_rpow (by norm_num) hr₀.le]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : r+1 ≤ 2*r)) hq
    have h₃ : (L:ℝ)^q * prediction β X L ≤ G * ((r:ℝ)^q * M) := by
      refine hb.trans ?_
      have h₄ := mul_le_mul h₂ h₁ (prediction_nonneg _ _) (by positivity)
      refine (mul_le_mul_of_nonneg_left (add_le_add_left h₄ (A * (r:ℝ)^q * M)) hF.le).trans_eq ?_
      unfold G
      ring
    have hLq := Real.rpow_pos_of_pos hL₀ q
    rw [Real.div_rpow hr₀.le hL₀.le]
    refine le_of_mul_le_mul_left (h₃.trans_eq ?_) hLq
    field_simp
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (prediction_of_bound (by omega : 0 < L) hX.bounded h).trans ?_
    apply le_mul_of_one_le_left hM.le
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.one_le_rpow _ hq
    rw [← mul_div_assoc,one_le_div hL₀]
    exact_mod_cast (by omega : L ≤ 4*r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
