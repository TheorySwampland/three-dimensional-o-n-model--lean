module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! The thermal prediction is the first absolute moment of the
updated observable and agrees with the fixed prediction at criticality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Contact (project project_continuous)

local notation "Ω" => SpinConfiguration 2

theorem prediction_nonneg (b : Length.Band) (W : Ω → ℝ) (n : ℕ) :
    0 ≤ prediction b W n :=
  integral_nonneg fun _ => abs_nonneg _

theorem prediction_add_le (b : Length.Band) (n : ℕ) {W V : Ω → ℝ}
    (hw : Continuous W) (hv : Continuous V) :
    prediction b (W+V) n ≤ prediction b W n + prediction b V n := by
  let D := box (n-1)
  let μ := (cube b n).toMeasure
  have hW := (project_continuous b D hw).abs.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hV := (project_continuous b D hv).abs.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  unfold prediction
  rw [← integral_add hW hV]
  refine integral_mono ((project_continuous b D (hw.add hv)).abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hW.add hV) fun σ => ?_
  let ρ := (updateLaw b D σ).toMeasure
  have hi := hw.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hj := hv.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  change |∫ τ, W τ + V τ ∂ρ| ≤ |∫ τ, W τ ∂ρ| + |∫ τ, V τ ∂ρ|
  rw [integral_add hi hj]
  exact abs_add_le _ _

theorem prediction_smul (b : Length.Band) (n : ℕ) (c : ℝ) (W : Ω → ℝ) :
    prediction b (c • W) n = |c| * prediction b W n := by
  simp only [prediction,project,Pi.smul_apply,smul_eq_mul,integral_const_mul,abs_mul]

theorem prediction_sub_le (b : Length.Band) (n : ℕ) {W V : Ω → ℝ}
    (hw : Continuous W) (hv : Continuous V) :
    prediction b (W-V) n ≤ prediction b W n + prediction b V n := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ V]
  exact (prediction_add_le b n hw (hv.const_smul (-1:ℝ))).trans_eq (by
    rw [prediction_smul,abs_neg,abs_one,one_mul])

theorem prediction_sum_le (b : Length.Band) (n : ℕ) {ι : Type*} (s : Finset ι)
    {F : ι → Ω → ℝ} (h : ∀ i ∈ s, Continuous (F i)) :
    prediction b (∑ i ∈ s, F i) n ≤ ∑ i ∈ s, prediction b (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prediction,project]
  | @insert i s hi ih =>
    have hF (j : ι) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have hs : Continuous (∑ j ∈ s, F j) := by
      rw [show (∑ j ∈ s, F j) = (fun σ => ∑ j ∈ s, F j σ) by
        funext σ
        rw [Finset.sum_apply]]
      exact continuous_finsetSum s hF
    simp only [Finset.sum_insert hi]
    exact (prediction_add_le b n (h i (Finset.mem_insert_self _ _)) hs).trans
      (add_le_add_right (ih hF) _)

theorem prediction_critical (b : Length.Band) (hb : b.val = betaChi)
    {W : Ω → ℝ} (hw : Measurable W) (n : ℕ) :
    prediction b W n = Stress.Fixed.prediction W n := by
  rw [Stress.Fixed.Construction.prediction_eq_integral hw]
  unfold prediction cube XY.freeLaw project
  rw [hb,Stress.Fixed.Construction.ContactGrid.aligned_exterior]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
