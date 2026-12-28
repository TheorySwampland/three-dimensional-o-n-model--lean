module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A strict prediction contraction for scalar readings

The defect of a hole is quadratic in the angular response. A strict
one-end exponent therefore supplies a fixed radius ratio for every
target power below twice that exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open WallGate WallGate.Thin

def ScalarStep (b : ℕ) (M p : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ X, IsScalarProbe X → DependsOn X (box r : Set Site) →
    ∃ Y : Observable, IsScalarProbe Y ∧ DependsOn Y (box (b*r) : Set Site) ∧
      (∀ σ, |Y σ| ≤ M * prediction X r) ∧
      prediction (X-Y) (b*r) ≤ (2 * (b : ℝ) ^ p)⁻¹ * prediction X r

variable {σ C K A p : ℝ} {d r : ℕ}

private theorem ratio_choice (hσ : 0 < σ) (hp : p < 2*σ) (C K A : ℝ) :
    ∃ d : ℕ, 8 ≤ d ∧ 5*K ≤ d ∧ C*(5/(d:ℝ))^σ ≤ 1/4 ∧
      A*A*(8*(C*(5/(d:ℝ))^σ)^2) ≤ (2*((2*d : ℕ) : ℝ)^p)⁻¹ := by
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (tendsto_rpow_atTop hσ).comp hh
  have h₂ := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp hh
  let F := 2 * (2:ℝ)^p * (A*A*(8*(C*(5:ℝ)^σ)^2))
  obtain ⟨d, hd, hd', h₃, h₄⟩ := ((eventually_ge_atTop 8).and
    ((hh.eventually_ge_atTop (5*K)).and
      ((h₁.eventually_ge_atTop (4*C*(5:ℝ)^σ)).and (h₂.eventually_ge_atTop F)))).exists
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨d, hd, hd', ?_, ?_⟩
  · change 4*C*(5:ℝ)^σ ≤ (d : ℝ)^σ at h₃
    rw [Real.div_rpow (by norm_num) hd0.le, ← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h₃]
  · change F ≤ (d : ℝ)^(2*σ-p) at h₄
    rw [Real.rpow_sub hd0, mul_comm (2 : ℝ) σ,
      Real.rpow_mul hd0.le, Real.rpow_two, le_div_iff₀ (by positivity)] at h₄
    unfold F at h₄
    rw [Real.div_rpow (by norm_num) hd0.le, Nat.cast_mul, Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) hd0.le]
    field_simp
    linarith only [h₄]

private theorem wall_response (h : PowerOne σ C K) (hr : 0 < r)
    (hd : 8 ≤ d) (hd' : 5*K ≤ d) :
    Angle.UniformCross (box (4*(2*d*r))) (box (4*r+1)) (cubeWall (2*d*r))
      (C*(5/(d : ℝ))^σ) := by
  have he : ((5*r : ℕ) : ℝ) / ((d*r : ℕ) : ℝ) = 5 / (d : ℝ) := by
    push_cast
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hr.ne')
  rw [← he]
  have hdR : 2 ≤ 2*d*r := (show 2 ≤ 2*d by omega).trans (Nat.le_mul_of_pos_right _ hr)
  refine h (5*r) (d*r) (by omega) ?_ 0 _ _ _ ?_ ?_
  · push_cast
    rw [← mul_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)
  · intro x hx
    rw [sub_zero]
    exact mem_box_norm.mp (Cut.box_subset (by omega) hx)
  · intro x hx
    rw [sub_zero]
    have hh := Hole.far_wall hdR hx
    rw [dist_zero_left] at hh
    push_cast at hh ⊢
    linarith only [hh]

theorem scalarStep_of_power (ht : Current.BoundedTwist) (h : PowerOne σ C K)
    (hσ : 0 < σ) (hp : p < 2*σ) :
    ∃ b : ℕ, 16 ≤ b ∧ ∃ M : ℝ, 0 < M ∧ ScalarStep b M p := by
  obtain ⟨A, hA, ha⟩ := heatedPinning ht
  obtain ⟨d, hd, hd', hsmall, hbound⟩ := ratio_choice hσ hp C K A
  refine ⟨2*d, by omega, A*A, mul_pos hA hA, fun r hr X hx hs => ?_⟩
  have hgap : 8*r < 2*d*r := Nat.mul_lt_mul_of_pos_right (by omega) hr
  have hw := wall_response h hr hd hd'
  have hu := Hole.hole_of_cross (by omega : 4*r+1 < 2*d*r) hw hsmall
  have hv := ha betaChi Threshold.betaChi_pos.le le_rfl r hr
  obtain ⟨Y, _, hY, hsup, hres, _, hi⟩ := Trim.clip_step hr hgap hA hA hv.1
    (hv.2 _ (by omega)) hu hx.bounded hs
  exact ⟨Y, hi hx, hY, hsup,
    hres.trans (mul_le_mul_of_nonneg_right hbound (prediction_nonneg X r))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
