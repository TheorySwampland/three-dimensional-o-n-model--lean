module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.L2

/-!
# A square-root estimate on the complete free wall

The bound keeps the initial free prediction separate from the full
variance. The two quantities are both controlled by a uniform bound
for the reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox inBox_bounded)
open MeasureTheory ProbabilityTheory Filter

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ} {X : Observable} {M : ℝ}

theorem power (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 2*r ≤ s →
      ∀ X : Observable, InBox ν r X → (∫ σ, X σ ∂ν.toMeasure) = 0 →
        prediction X s ≤ C * Real.sqrt ((r:ℝ) / s) *
          (prediction X r + Real.sqrt (variance X ν.toMeasure)) := by
  obtain ⟨C,hC,h⟩ := Shell.transfers hν ht (p := 1/2) (by norm_num)
  refine ⟨C * 20, by positivity, ?_⟩
  filter_upwards [h.l2 hν, eventually_ge_atTop 1] with r htr hr s hs X hX hx
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hu : Real.sqrt (150 * (1 + (r:ℝ))) ≤ 20 * Real.sqrt r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hr']
  have hh := htr s hs X hX.measurable hX.memLp hX.dependsOn
    (Real.sqrt (150 * (1 + (r:ℝ))) * Real.sqrt (variance X ν.toMeasure))
    (by positivity) fun k hk _ => by
      rw [← Real.sqrt_eq_rpow]
      exact mirror_le hν hX hx (by omega)
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hh
  rw [Real.sqrt_div (Nat.cast_nonneg _),← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀' (Real.sqrt_pos.mpr hs')]
  refine hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (prediction_nonneg _ _))
      (by norm_num : (1:ℝ) ≤ 20)) (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))) hC.le
      |>.trans_eq ?_)
  ring

theorem bounded_power (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 2*r ≤ s →
      ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
      (∫ σ, X σ ∂ν.toMeasure) = 0 → ∀ M : ℝ, (∀ σ, |X σ| ≤ M) →
        prediction X s ≤ C * Real.sqrt ((r:ℝ) / s) * M := by
  obtain ⟨C,hC,h⟩ := power hν ht
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r hp hr s hs X hX hloc hx M hM
  have hi : (∫ σ, |X σ| ∂(freeCube r).toMeasure) ≤ M := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (hX.integrable (freeCube r)).abs (integrable_const _) hM
  have hb := (prediction_le_integral hr hX.1 (hX.integrable _)).trans hi
  have hv : Real.sqrt (variance X ν.toMeasure) ≤ M := by
    refine Real.sqrt_le_iff.mpr ⟨(prediction_nonneg _ _).trans hb, ?_⟩
    refine (variance_le_sq_of_bounded (.of_forall fun σ => abs_le.mp (hM σ))
      hX.1.aemeasurable).trans_eq ?_
    ring
  exact (hp _ hs _ (inBox_bounded ν hX hloc) hx).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hb hv) (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
