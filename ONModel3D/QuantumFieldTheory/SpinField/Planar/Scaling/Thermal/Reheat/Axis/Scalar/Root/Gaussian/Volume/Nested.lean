module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Algebra

/-! Absolute predictions on nested free cubes. The larger cube is
compared at the wall of the smaller one, at the same temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical MeasureTheory StatisticalMechanics PhaseDiagram
open Contact (project project_continuous project_depends)
open Infrared.Panel.White

local notation "Ω" => SpinConfiguration 2

theorem prediction_le_first (b : Length.Band) {n : ℕ} (hn : 1 ≤ n) {W : Ω → ℝ}
    (hw : Continuous W) : prediction b W n ≤ ∫ σ, |W σ| ∂(cube b n).toMeasure := by
  have hi := hw.abs.integrable_of_hasCompactSupport (μ := (cube b n).toMeasure) (.of_compactSpace _)
  rw [prediction,(updates b hn).integral hi]
  exact integral_mono ((project_continuous b _ hw).abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((updates b hn).integrable hi) fun σ => abs_integral_le_integral_abs

theorem prediction_le_norm (b : Length.Band) {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {W : Ω → ℝ}
    (hw : Continuous W) : prediction b W n ≤ lpNorm W p (cube b n).toMeasure := by
  have h := hw.memLp_of_hasCompactSupport (μ := (cube b n).toMeasure) (p := (p:ENNReal))
    (.of_compactSpace _)
  refine (prediction_le_first b hn hw).trans ?_
  have he : (∫ σ, |W σ| ∂(cube b n).toMeasure) = lpNorm W 1 (cube b n).toMeasure := by
    rw [lpNorm_one_eq_integral_norm hw.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  rw [he]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hp))

theorem prediction_nested (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Length.Band) {W : Ω → ℝ} {r n : ℕ}, 1 ≤ r → r ≤ n →
      Continuous W → DependsOn W (box (r-1) : Set Site) →
      prediction b W n ≤ D * prediction b W r := by
  obtain ⟨D,hD,hh⟩ := Stress.Fixed.Construction.WallGate.heatedPinning ht
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro b W r n hr hn hw hl
  refine (short b hw (Cut.box_subset (by omega : r-1 ≤ n-1)) (updates b (by omega))).trans ?_
  have hb := Length.in_band b.property
  have hbox : move 0 (box (4*r)) ⊆ box (4*n) := by
    rw [Tower.centered]
    exact Cut.box_subset (by omega)
  have hd := (Spatial.Reference.finite_box b hr hD (hh _ hb.1.le hb.2 r hr).1 hbox
    XY.aligned).weaken (le_max_right 1 D)
  rw [Tower.centered,Tower.centered] at hd
  refine hd _ (project_continuous b _ hw).abs (fun _ => abs_nonneg _) ?_
  intro σ τ he
  refine congrArg (fun y : ℝ => |y|) (project_depends b _ hw hl fun i hi => he i ?_)
  exact Cut.box_subset (by omega : r-1+1 ≤ r) (Activation.neighborhood_box _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
