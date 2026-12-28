module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Uniqueness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Prediction

/-!
# Sharp bounds and uniqueness of the signed matrix response

The scalar estimate on admissible probes controls each matrix element
on arbitrary internal scalars, with the measured factor kept in the bound.
Slow variation then gives domination by the free first moment with any
positive power loss.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Construction (freeCube prediction_le_integral HasDualBound)
open scoped Topology

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration} {c : Part} {δ : ℝ}

/-- The scale factor is retained here, before any loss of a small power. -/
theorem dualTensor_prediction (h : Calibrated ν Δ B z D)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (A : Tensor) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X, IsScalarProbe X →
      DependsOn X (box n : Set Site) →
      |contraction A (dualTensor D c X)| * D.factor c n ≤ C * ((n : ℝ) ^ 3 * prediction X n) := by
  obtain ⟨M, hM, hm⟩ := hb.estimate
  have hp := abs_pos.mpr (polarization_norm_ne_zero c)
  have ha := projectionCost_nonneg c A
  refine ⟨|contraction (polarization c) (polarization c)| * M * (projectionCost c A + 1),
    by positivity, ?_⟩
  filter_upwards [hm] with n hn X hX hx
  have h₁ := hn _ (hX.projectAlong c A) (projectAlong_dependsOn c A hx)
  have h₂ : prediction (projectAlong c A X) n ≤ (projectionCost c A + 1) * prediction X n := by
    exact (prediction_projectAlong_le hX.bounded c A n).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (prediction_nonneg X n))
  rw [h.contraction_dualTensor c hX, abs_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (n : ℝ) ^ 3)) hM.le) hp.le).trans_eq ?_
  ring

theorem dualTensor_density_bound (h : Calibrated ν Δ B z D)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (hδ : 0 < δ) :
    HasLocalDensityBound (dualTensor D c) δ := by
  intro i j
  obtain ⟨C, hC, hpred⟩ := h.dualTensor_prediction hb (Matrix.single i j 1)
  obtain ⟨_, _, hc⟩ := h
  obtain ⟨hp, _, hs, _⟩ := hc c
  have hsmall := (hs.tendsto_rpow_neg_div hp hδ).eventually (gt_mem_nhds zero_lt_one)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpred, hsmall, eventually_gt_atTop 0] with n hn hw hn' X hX hx
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hlow : 1 ≤ (n : ℝ) ^ δ * D.factor c n := by
    have he := (div_lt_one (hp n)).mp hw
    have hl := mul_le_mul_of_nonneg_left he.le (Real.rpow_pos_of_pos hn₀ δ).le
    rwa [← Real.rpow_add hn₀, add_neg_cancel, Real.rpow_zero] at hl
  have he := hn X hX hx
  rw [contraction_single] at he
  have hx' := prediction_le_integral hn' hX.bounded.1 (hX.bounded.integrable (freeCube n))
  calc
    _ ≤ |dualTensor D c X i j| * ((n : ℝ) ^ δ * D.factor c n) :=
      le_mul_of_one_le_right (abs_nonneg _) hlow
    _ = (n : ℝ) ^ δ * (|dualTensor D c X i j| * D.factor c n) := mul_left_comm _ _ _
    _ ≤ (n : ℝ) ^ δ * (C * ((n : ℝ) ^ 3 * ∫ σ, |X σ| ∂(freeCube n).toMeasure)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hx' (by positivity)) hC.le)) (by positivity)
    _ = _ := by rw [Real.rpow_add hn₀, Real.rpow_ofNat]; ring

/-- The same loss threshold works for both cubic types. The value of a
functional is compared only on its domain of local scalar probes. -/
theorem dualTensor_characterization (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ c : Part, HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : Part,
      let U := template Δ B z (D.base c) (polarization c)
      IsTensorDual c U (dualTensor D c) ∧
      (∀ δ : ℝ, 0 < δ → HasLocalDensityBound (dualTensor D c) δ) ∧
      ∀ L : Observable → Tensor, IsTensorDual c U L →
        ∀ δ : ℝ, δ < η → HasLocalDensityBound L δ →
        ∀ X, IsScalarProbe X → L X = dualTensor D c X := by
  obtain ⟨η, hη, hu⟩ := h.unique_dualTensor hν
  exact ⟨η, hη, fun c =>
    ⟨h.isTensorDual hν c, fun _ hδ => h.dualTensor_density_bound (hb c) hδ, hu c⟩⟩

end Calibrated
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
