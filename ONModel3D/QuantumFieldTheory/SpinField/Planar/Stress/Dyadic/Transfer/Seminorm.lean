module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test

/-! The signed wall reading is a seminorm on integrable local tests.
A correction with zero resampling costs only its approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics ProbabilityTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {X Y : Observable}

theorem PreservesWall.ae_integrable (hw : PreservesWall ν r) (hi : Integrable X ν.toMeasure) :
    ∀ᵐ σ ∂ν.toMeasure, Integrable X (wallKernel r σ) := by
  have hk : Integrable X (wallKernel r ∘ₘ ν.toMeasure) := by rwa [hw]
  rw [Measure.comp_eq_comp_const_apply] at hk
  exact hk.ae_of_comp

theorem PreservesWall.bound (hw : PreservesWall ν r) (hi : Integrable X ν.toMeasure) :
    wallReading ν X r ≤ ∫ σ, |X σ| ∂ν.toMeasure := by
  rw [hw.integral hi.abs]
  exact integral_mono (hw.integrable hi).abs (hw.integrable hi.abs)
    (fun _ => abs_integral_le_integral_abs)

theorem PreservesWall.add_le (hw : PreservesWall ν r)
    (hX : Integrable X ν.toMeasure) (hY : Integrable Y ν.toMeasure) :
    wallReading ν (X + Y) r ≤ wallReading ν X r + wallReading ν Y r := by
  unfold wallReading
  rw [← integral_add (hw.integrable hX).abs (hw.integrable hY).abs]
  refine integral_mono_ae (hw.integrable (hX.add hY)).abs
    ((hw.integrable hX).abs.add (hw.integrable hY).abs) ?_
  filter_upwards [hw.ae_integrable hX, hw.ae_integrable hY] with σ hx hy
  change |∫ τ, (X + Y) τ ∂wallKernel r σ| ≤ _
  rw [integral_add' hx hy]
  exact abs_add_le _ _

theorem wallReading_smul (ν : ProbabilityMeasure (SpinConfiguration 2))
    (X : Observable) (r : ℕ) (a : ℝ) :
    wallReading ν (a • X) r = |a| * wallReading ν X r := by
  simp only [wallReading, gibbsAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul, abs_mul]

theorem PreservesWall.sub_le (hw : PreservesWall ν r)
    (hX : Integrable X ν.toMeasure) (hY : Integrable Y ν.toMeasure) :
    wallReading ν (X - Y) r ≤ wallReading ν X r + wallReading ν Y r := by
  have h := hw.add_le hX (hY.smul (-1 : ℝ))
  rw [wallReading_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem PreservesWall.bound_of_zero (hw : PreservesWall ν r)
    (hx : Integrable X ν.toMeasure) (he : Integrable (X - Y) ν.toMeasure)
    (hz : ∀ᵐ σ ∂ν.toMeasure, Integrable Y (wallKernel r σ) ∧
      gibbsAverage (box (r - 1)) Y σ = 0) :
    wallReading ν X r ≤ ∫ σ, |X σ - Y σ| ∂ν.toMeasure := by
  refine le_trans (le_of_eq ?_) (hw.bound he)
  refine integral_congr_ae ?_
  filter_upwards [hw.ae_integrable hx, hz] with σ hs hσ
  change |∫ τ, X τ ∂wallKernel r σ| = |∫ τ, (X - Y) τ ∂wallKernel r σ|
  have hzero : (∫ τ, Y τ ∂wallKernel r σ) = 0 := hσ.2
  rw [integral_sub' hs hσ.1, hzero, sub_zero]

theorem PreservesWall.sum_le (hw : PreservesWall ν r)
    {I : Type*} {L : Finset I} {F : I → Observable}
    (hF : ∀ i ∈ L, Integrable (F i) ν.toMeasure) :
    wallReading ν (∑ i ∈ L, F i) r ≤ ∑ i ∈ L, wallReading ν (F i) r := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [wallReading, gibbsAverage]
  | @insert i L hi ih =>
    have hh : ∀ j ∈ L, Integrable (F j) ν.toMeasure :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hw.add_le (hF i (Finset.mem_insert_self _ _))
      (integrable_finsetSum' _ hh)).trans (add_le_add le_rfl (ih hh))

/-- Compare a chain reading with its linear term without losing the
conditional cancellation on the latter. -/
theorem PreservesWall.weighted (hw : PreservesWall ν r)
    {I : Type*} {L : Finset I} {F : I → Observable} {a e : I → ℝ} {E : ℝ}
    (hX : Integrable X ν.toMeasure) (hF : ∀ i ∈ L, Integrable (F i) ν.toMeasure)
    (hf : ∀ i ∈ L, wallReading ν (F i) r ≤ e i)
    (he : (∫ σ, |X σ - (∑ i ∈ L, a i • F i) σ| ∂ν.toMeasure) ≤ E) :
    wallReading ν X r ≤ E + ∑ i ∈ L, |a i| * e i := by
  let Y := ∑ i ∈ L, a i • F i
  have hi : ∀ i ∈ L, Integrable (a i • F i) ν.toMeasure :=
    fun i h => (hF i h).smul _
  have hy : Integrable Y ν.toMeasure := integrable_finsetSum' L hi
  have hh := hw.add_le (hX.sub hy) hy
  rw [sub_add_cancel] at hh
  refine hh.trans (add_le_add ((hw.bound (hX.sub hy)).trans he) ((hw.sum_le hi).trans ?_))
  refine Finset.sum_le_sum fun i h => ?_
  rw [wallReading_smul]
  exact mul_le_mul_of_nonneg_left (hf i h) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
