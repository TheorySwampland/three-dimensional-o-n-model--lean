module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Free

/-! The odd part of the true channel differs from its first response
by a term controlled by the two-frequency determinant. Integrating the
determinant defect costs just the excess of the aligned zero mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Mode

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Surface

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {A D : Finset Site}

private theorem scalar {t u g e a b x y : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (he : 0 ≤ e)
    (htail : |a - g - x| ≤ 4*g*u) (hs : |g - b| ≤ 4*g*u)
    (hd : (t * (x-y)) ^ 2 ≤ 4*g*u*e) :
    |t * (a - b - y)| ≤ 2*g*u + e := by
  have h₁ : |t * (x-y)| ≤ g*u + e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact hd.trans (by nlinarith only [sq_nonneg (g*u-e)])
  obtain ⟨h₂,h₃⟩ := abs_le.mp htail
  obtain ⟨h₄,h₅⟩ := abs_le.mp hs
  have h₆ := mul_le_mul_of_nonneg_right ht' (mul_nonneg hg hu)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,h₆,
    mul_le_mul_of_nonneg_left h₂ ht.le,mul_le_mul_of_nonneg_left h₃ ht.le,
    mul_le_mul_of_nonneg_left h₄ ht.le,mul_le_mul_of_nonneg_left h₅ ht.le]

def difference (μ : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) (x : Pattern 2 A) : ℝ :=
  channel betaChi μ D A σ x - Angle.signAverage betaChi μ D A σ x -
    (model betaChi μ D A (signal betaChi μ D A σ) x - 1)

def cost (μ : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) (x : Pattern 2 A) : ℝ :=
  2 * ground betaChi μ D A σ x * harmonic betaChi μ D A 2 + defect betaChi μ D A σ x

theorem point (a : FreeReference ν μ D) (ha : A ⊆ D)
    (ht : 0 < harmonic betaChi μ D A 1) (hs : harmonic betaChi μ D A 1 ≤ 1/8)
    (σ : SpinConfiguration 2) (x : Pattern 2 A) :
    |harmonic betaChi μ D A 1 * difference μ D A σ x| ≤ cost μ D A σ x := by
  have hi := a.invariant _ ha
  have hm := Angle.modes betaChi_pos.le hi ha ht hs σ
  exact scalar ht hs (Angle.harmonic_nonneg betaChi_pos.le μ ha 2)
    (ground_pos _ _ _ _ _ _).le (Angle.determinant betaChi_pos.le hi ha ht σ x).1
    (hm.tail x) (Angle.signAverage_tail betaChi_pos.le μ ha hs σ x) (hm.determinant x)

theorem continuous_cost (μ : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) : Continuous (cost μ D A σ) :=
  ((continuous_const.mul (continuous_curry σ (joint_ground _ _ _ _))).mul
    continuous_const).add (continuous_defect ..)

def budget (μ : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) :=
  2 * harmonic betaChi μ D A 2 + 2 * (1 - fraction betaChi μ D A σ)

theorem cost_integral (a : FreeReference ν μ D) (ha : A ⊆ D) (σ : SpinConfiguration 2) :
    (∫ x, cost μ D A σ x ∂base μ A) = budget μ D A σ := by
  have hz := (a.inside A ha).window
  have hi : Integrable (ground betaChi μ D A σ) (base μ A) :=
    (continuous_curry σ (joint_ground _ _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold cost budget
  rw [integral_add ((hi.const_mul _).mul_const _)
    ((continuous_defect ..).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_mul_const, integral_const_mul, ground_mass hz ha, defect_mean hz ha, mul_one]

theorem continuous_budget (μ : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site) :
    Continuous (budget μ D A) :=
  continuous_const.add (continuous_const.mul (continuous_const.sub (continuous_fraction ..)))

theorem budget_integral (a : FreeReference ν μ D) (ha : A ⊆ D)
    (ht : 0 < harmonic betaChi μ D A 1) (hs : harmonic betaChi μ D A 1 ≤ 1/8) :
    (∫ σ, budget μ D A σ ∂μ.toMeasure) ≤ 18 * harmonic betaChi μ D A 2 := by
  have hi := a.invariant _ ha
  have hp := Angle.one_le_peak betaChi_pos.le hi a.inside ha ht
  have hu := (Angle.peak_upper betaChi_pos.le μ ha hs (a.orthogonal D le_rfl A ha)).2
  have he : 1 - 1 / peak betaChi μ D A ≤ 8 * harmonic betaChi μ D A 2 := by
    rw [show 1 - 1 / peak betaChi μ D A =
      (peak betaChi μ D A - 1) / peak betaChi μ D A from by
        rw [sub_div, div_self (peak_pos _ _ _ _).ne']]
    exact (div_le_self (sub_nonneg.mpr hp) hp).trans (by linarith only [hu])
  have hf : Integrable (fraction betaChi μ D A) μ.toMeasure :=
    (continuous_fraction ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold budget
  have hfi : Integrable (fun σ => 2 * (1 - fraction betaChi μ D A σ)) μ.toMeasure :=
    ((integrable_const (1 : ℝ)).sub hf).const_mul _
  rw [integral_add (integrable_const _) hfi,
    integral_const, integral_const_mul, integral_sub (integrable_const _) hf,
    hi.fraction_average (a.inside D le_rfl)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Mode
end
