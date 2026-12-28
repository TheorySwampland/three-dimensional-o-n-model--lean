module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Extension

/-!
# The disk identity for the two absolute spin coordinates

Integrate first along one coordinate of the unit disk, or along its
radii. The horizontal Jacobian vanishes at zero amplitude.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open MeasureTheory StatisticalMechanics

namespace Disk

theorem signed (i j : Fin 2) (hij : i ≠ j) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ σ : Spin 2, (σ.val i)^2 *
        (∫ p in (0 : ℝ)..1, f (p * σ.val i) (σ.val j)) ∂sphereLaw 2) =
      ∫ p in (0 : ℝ)..1, p * ∫ σ : Spin 2, f (p * σ.val i) (p * σ.val j) ∂sphereLaw 2 := by
  let F : C(Square, ℝ) := ⟨fun z => f z.1.val z.2.val,
    hf.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩
  have he (x y : Side) : F (x,y) = f x.val y.val := rfl
  rw [← horizontal_apply i j F f he, ← radial_apply i j F f he, equality hij]

private theorem horizontal_abs (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    |x| * (∫ r in (0 : ℝ)..|x|, f r |y|) =
      x^2 * ∫ p in (0 : ℝ)..1, f |p*x| |y| := by
  have he := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun r => f r |y|) |x|
  rw [zero_mul, one_mul] at he
  rw [← he, ← mul_assoc, ← sq, sq_abs]
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p hp
  rw [Set.uIcc_of_le zero_le_one] at hp
  simp only [abs_mul, abs_of_nonneg hp.1]

end Disk

/-- The two sweeps of the unit disk agree for every continuous mark.
The sign at either endpoint can be discarded. -/
theorem disk (i j : Fin 2) (hij : i ≠ j) (f : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ σ : Spin 2, |σ.val i| *
        (∫ r in (0 : ℝ)..|σ.val i|, f r |σ.val j|) ∂sphereLaw 2) =
      ∫ p in (0 : ℝ)..1, p *
        ∫ σ : Spin 2, f (p * |σ.val i|) (p * |σ.val j|) ∂sphereLaw 2 := by
  have hh := Disk.signed i j hij (fun x y => f |x| |y|)
    (hf.comp (continuous_fst.abs.prodMk continuous_snd.abs))
  simp_rw [Disk.horizontal_abs f]
  refine hh.trans ?_
  apply intervalIntegral.integral_congr
  intro p hp
  rw [Set.uIcc_of_le zero_le_one] at hp
  simp only [abs_mul, abs_of_nonneg hp.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
