module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Interval

/-! The allowable magnetization is fixed by the covering multiplicity.
The price paid for an endpoint is proportional to the reciprocal of
the work in the chosen box, even for arbitrarily small positive work. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)


open Filter NonGaussian Threshold
open MeasureTheory (ProbabilityMeasure)
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level)
open Current.Field (work magnet magnet_pos rotor work_pos)
open Row (ball volume factor volume_ge volume_pos)

def error (L : ℕ) := (12 * volume (L+1)^3)⁻¹

theorem error_pos (L : ℕ) : 0 < error L := by
  have := volume_pos (L+1)
  unfold error
  positivity

theorem error_le (L : ℕ) : error L ≤ 1 := by
  unfold error
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (volume_ge _)))

theorem error_bound (L : ℕ) : 12 * volume (L+1)^3 * error L ≤ 1 := by
  have := volume_pos (L+1)
  exact (mul_inv_cancel₀ (by positivity : 12 * volume (L+1)^3 ≠ 0)).le

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : ℝ}

theorem weak (L : ℕ) (hK : 0 < K) :
    ∃ a : ℝ, 0 < a ∧ ∀ u m : ℝ, 0 < u → 0 < m → m ≤ a * Real.sqrt u →
      (2*m)^2 ≤ u ∧ factor L * K * (2*m)^2 * volume L ≤ error L * u := by
  let H := 4 + 4 * factor L * K * volume L
  have hf : 0 < factor L := Real.exp_pos _
  have hv := volume_pos L
  have he := error_pos L
  have hH : 0 < H := by unfold H; positivity
  refine ⟨Real.sqrt (error L / H),by positivity,fun u m hu hm ha => ?_⟩
  have h := pow_le_pow_left₀ hm.le ha 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hu.le,div_mul_eq_mul_div,
    le_div_iff₀ hH] at h
  have h₁ : 0 ≤ 4 * factor L * K * volume L * m^2 := by positivity
  unfold H at h
  constructor
  · linarith only [h₁,h,mul_le_mul_of_nonneg_right (error_le L) hu.le]
  · linarith only [h,sq_nonneg m]

theorem entry_parameters (hν : IsFreeBoundaryState betaChi ν) {L t : ℕ} {h : ℝ}
    (hK : 0 < K) (ht : 1 ≤ t) (hh : 0 < h)
    (hu : factor L * K * (2 * magnet h)^2 * volume L ≤ error L * boxDensity ν t) :
    factor L * K * (2 * magnet h) * 2 ≤ (work t h)⁻¹ * h * boxSum ν t ∧
    factor L * K * (2 * magnet h)^2 * (volume L * (t:ℝ)^3) ≤ error L * boxSum ν t := by
  have hm := magnet_pos hh
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hX := boxSum_pos hν t
  rw [boxDensity,← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  refine ⟨?_,by rwa [← mul_assoc]⟩
  have he := mul_le_mul_of_nonneg_right (error_le L) hX.le
  have hi := hu.trans (he.trans_eq (one_mul _))
  have h₁ : factor L * K * (2*magnet h)^2 * (t:ℝ)^3 ≤ boxSum ν t := by
    have hf : 0 < factor L := Real.exp_pos _
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (by positivity) (volume_ge L)) (by positivity)).trans hi
  unfold work
  field_simp
  linarith only [h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
