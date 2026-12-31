module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Bubble

/-! The same axial power controls both magnetic scales. A fixed power
majorizes intermediate ratios, while the final estimate retains the
exact two-point normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open MeasureTheory PhaseDiagram QuantumFieldTheory.SpinField
open NonGaussian.Threshold (axial axial_pos)

structure Growth (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop where
  pos : 0 < C
  bound : ∀ (b : Bool) (s r h : ℕ), 0 < r → r ≤ h →
    weight ν b s r ≤ C * ((h:ℝ)/r)^(7/4:ℝ) * weight ν b s h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β C : ℝ}

theorem Growth.double (hg : Growth ν C) (b : Bool) (s : ℕ) {r : ℕ} (hr : 0 < r) :
    weight ν b s r ≤ C * (2:ℝ)^(7/4:ℝ) * weight ν b s (2*r) := by
  have h := hg.bound b s r (2*r) hr (by omega)
  rwa [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'] at h

theorem growth [NonGaussian.IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (hp : Determinant.AxialPower β) : ∃ C : ℝ, Growth ν C := by
  obtain ⟨η,C,hη,hC,h⟩ := hp
  rw [← free_unique hν (NonGaussian.Threshold.free_boundary (β := β))] at h
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun b s r n hr hn => ?_⟩
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (hr.trans_le hn)
  have h₁ : 1 ≤ (n:ℝ)/r := (one_le_div hr').mpr (Nat.cast_le.mpr hn)
  have h₂ : Real.sqrt (axial ν r) ≤
      Real.sqrt C * ((n:ℝ)/r)^(3/4:ℝ) * Real.sqrt (axial ν n) := by
    have ha := Real.sqrt_le_sqrt ((h r n hr hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁
        (sub_le_self _ hη.le)) hC.le) (axial_pos hν n).le))
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hC.le,Real.sqrt_eq_rpow
      (((n:ℝ)/r)^(3/2:ℝ)),← Real.rpow_mul (by positivity),show (3/2:ℝ)*(1/2) = 3/4 by norm_num] at ha
    exact ha
  have h₃ : (if b then (s:ℝ)/r else 1) ≤
      ((n:ℝ)/r) * (if b then (s:ℝ)/n else 1) := by
    split
    · rw [mul_comm,div_mul_div_cancel₀ hn'.ne']
    rwa [mul_one]
  unfold weight
  refine (mul_le_mul h₃ (div_le_div_of_nonneg_right h₂ (Real.sqrt_nonneg _))
    (by positivity) (by split <;> positivity)).trans_eq ?_
  rw [show (7/4:ℝ) = 1 + 3/4 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
