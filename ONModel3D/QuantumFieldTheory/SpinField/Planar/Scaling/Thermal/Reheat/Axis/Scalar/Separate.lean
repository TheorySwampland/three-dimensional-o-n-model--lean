module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Read

/-! Away from a null hyperplane, a transverse coordinate separates the
trace insertion from both points of an axial magnetic pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical MeasureTheory QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

theorem separate (r : ℝ) :
    ∀ᵐ y : Point 2, ∃ j : Fin 3, 0 < |y j| ∧ axisPoint r j = 0 := by
  have h : ∀ᵐ y : Point 2, y 1 ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 1 0
  filter_upwards [h] with y hy
  exact ⟨1, abs_pos.mpr hy, by simp [axisPoint]⟩

theorem zero_pair {A : FieldLaw 2 → ℝ} {Q : FieldLaw 2} {r : ℝ} {f : Point 2 → ℝ}
    (hb : ∀ (y : Point 2) (j : Fin 3), 0 < |y j| → axisPoint r j = 0 →
      ∃ C : ℝ, |f y| ^ 2 ≤ C * kernel A Q (axisPoint |y j|))
    (hθ : ∀ t > (0:ℝ), kernel A Q (axisPoint t) = 0) :
    f =ᵐ[volume] 0 := by
  filter_upwards [separate r] with y hy
  obtain ⟨j, hp, hz⟩ := hy
  obtain ⟨C, hC⟩ := hb y j hp hz
  rw [hθ _ hp, mul_zero, sq_abs] at hC
  exact sq_eq_zero_iff.mp (hC.antisymm (sq_nonneg _))

/-- Any translated sum of the reference profile vanishes with that profile. -/
theorem zero_reference {ι : Type*} [Fintype ι] {f : Point 2 → ℝ}
    (hf : f =ᵐ[volume] 0) (x : ι → Point 2) (χ : Point 2 → ℝ) (M N : ℝ) :
    (fun y => M * ∑ i, χ (y - x i) * f (y - x i) / N) =ᵐ[volume] 0 := by
  have ht (i : ι) : ∀ᵐ y ∂(volume : Measure (Point 2)), f (y - x i) = 0 :=
    (measurePreserving_sub_right volume (x i)).quasiMeasurePreserving.ae hf
  filter_upwards [ae_all_iff.mpr ht] with y hy
  simp [hy]

theorem zero_response {ι : Type*} [Fintype ι] {f g : Point 2 → ℝ}
    (hf : f =ᵐ[volume] 0) (hg : g =ᵐ[volume] 0)
    (x : ι → Point 2) (χ : Point 2 → ℝ) (M N : ℝ) :
    (fun y => f y - M * ∑ i, χ (y - x i) * g (y - x i) / N) =ᵐ[volume] 0 := by
  filter_upwards [hf, zero_reference hg x χ M N] with y hfy hgy
  exact sub_eq_zero.mpr (hfy.trans hgy.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
