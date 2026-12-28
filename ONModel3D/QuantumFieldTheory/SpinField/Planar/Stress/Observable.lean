module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion

/-!
# Bounded lattice observables

The templates and spin coordinates are continuous on the compact configuration space.
For a local probe the measurability and bound come from admissibility. Neither
calibration nor stationarity of the sampling measure is needed for integrability.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory
open scoped InnerProductSpace

/-- Pointwise bounded Borel observables on the entire spin configuration space. -/
def IsBoundedObservable (X : Observable) : Prop :=
  Measurable X ∧ ∃ C : ℝ, ∀ σ, |X σ| ≤ C

namespace IsBoundedObservable

variable {X Y : Observable}

theorem of_continuous (h : Continuous X) : IsBoundedObservable X := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable, C, fun σ => by simpa only [Real.norm_eq_abs] using hC σ (Set.mem_univ σ)⟩

theorem of_admissible {c : Part} (h : Admissible c X) : IsBoundedObservable X :=
  ⟨h.1, h.2.1⟩

theorem integrable (h : IsBoundedObservable X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable X ν.toMeasure := by
  obtain ⟨C, hC⟩ := h.2
  exact Integrable.of_bound h.1.aestronglyMeasurable C
    (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hC σ)

theorem smul (h : IsBoundedObservable X) (u : ℝ) : IsBoundedObservable (u • X) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨measurable_const.mul h.1, |u| * C, fun σ => ?_⟩
  change |u * X σ| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC σ) (abs_nonneg _)

theorem mul (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    IsBoundedObservable (fun σ => X σ * Y σ) := by
  obtain ⟨C, hC⟩ := hX.2
  obtain ⟨D, hD⟩ := hY.2
  refine ⟨hX.1.mul hY.1, C * D, fun σ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC σ) (hD σ) (abs_nonneg _) ((abs_nonneg _).trans (hC σ))

theorem prod {ι : Type} [Fintype ι] (X : ι → Observable) (h : ∀ i, IsBoundedObservable (X i)) :
    IsBoundedObservable (fun σ => ∏ i, X i σ) := by
  choose C hC using fun i => (h i).2
  refine ⟨Finset.measurable_fun_prod _ (fun i _ => (h i).1), ∏ i, C i, fun σ => ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hC i σ

theorem translate (h : IsBoundedObservable X) (x : Site) :
    IsBoundedObservable (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate x σ)) := by
  obtain ⟨C, hC⟩ := h.2
  have hm : Measurable (QFTInfra.Lattice.MaximalCorrelation.translate (S := Spin 2) x) :=
    Measurable.of_eval fun y => measurable_pi_apply (x + y)
  exact ⟨h.1.comp hm, C, fun σ => hC _⟩

end IsBoundedObservable

theorem coordinate_bounded (x : Site) (i : Fin 2) :
    IsBoundedObservable (fun σ => (σ x).val i) := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ x).val) :=
    (continuous_apply x).subtypeVal
  exact .of_continuous ((EuclideanSpace.proj i).continuous.comp hc)

theorem template_continuous (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor) :
    Continuous (template Δ B z R A) := by
  have hc (x : Site) : Continuous (fun σ : SpinConfiguration 2 => (σ x).val) :=
    (continuous_apply x).subtypeVal
  unfold template stress
  exact continuous_const.mul <| continuous_const.mul <| continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun s _ => continuous_const.mul <| (hc _).inner (hc _)

theorem template_bounded (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor) :
    IsBoundedObservable (template Δ B z R A) :=
  .of_continuous (template_continuous Δ B z R A)

theorem readPart_continuous (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (c : Part) (W : Width) :
    Continuous (readPart Δ B z D a k A c W) := by
  cases W with
  | reference => exact (template_continuous Δ B z _ _).const_smul _
  | growing R => exact ((template_continuous Δ B z _ _).const_smul _).const_smul _
  | calibrated R => exact ((template_continuous Δ B z _ _).const_smul _).const_smul _

theorem readTensor_continuous (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) :
    Continuous (readTensor Δ B z D a k A W) :=
  (readPart_continuous Δ B z D a k A .diagonal (W .diagonal)).add
    (readPart_continuous Δ B z D a k A .shear (W .shear))

theorem readTensor_bounded (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) :
    IsBoundedObservable (readTensor Δ B z D a k A W) :=
  .of_continuous (readTensor_continuous Δ B z D a k A W)

theorem reading_bounded (Δ B : ℝ) (z : Spacing → Spacing) {D : Calibration} {a : ℕ → Spacing}
    (b : Spacing) (k : ℕ) {s : Slot} (hs : Allowed D a s) :
    IsBoundedObservable (reading Δ B z D b k s) := by
  cases s with
  | spin i => exact (coordinate_bounded 0 i).smul (z b).val
  | tensor A W => exact readTensor_bounded Δ B z D b k A W
  | probe c X => exact (IsBoundedObservable.of_admissible (c := c) (X := X) hs).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
