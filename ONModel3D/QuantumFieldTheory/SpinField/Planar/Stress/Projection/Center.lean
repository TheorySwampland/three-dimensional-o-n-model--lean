module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Centering in a cubic law

An odd mirror centers each projected probe. The two cubic types are
orthogonal at a common center. The finite polarization expansion transfers
centering to every prescription, including growing widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {c : Part}

theorem integral_signedPermutation (hc : HasCubicSymmetry ν)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (hX : Measurable X) :
    (∫ σ, X (σ ∘ signedPermutation π (direction ∘ s)) ∂ν.toMeasure) =
      ∫ σ, X σ ∂ν.toMeasure := by
  have hm := hc π (direction ∘ s) (fun i => by
    simp only [Function.comp_apply]
    cases s i <;> simp [direction])
  have hi := integral_map hm.aemeasurable hX.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

private theorem centered_of_odd (hc : HasCubicSymmetry ν) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (hX : Measurable X)
    (h : ∀ σ, X (σ ∘ signedPermutation π (direction ∘ s)) = -X σ) :
    (∫ σ, X σ ∂ν.toMeasure) = 0 := by
  have hi := integral_signedPermutation hc π s hX
  simp only [h, integral_neg] at hi
  exact neg_eq_self.mp hi

theorem Admissible.integral_zero (h : Admissible c X) (hc : HasCubicSymmetry ν) :
    (∫ σ, X σ ∂ν.toMeasure) = 0 := by
  cases c
  · exact centered_of_odd hc (Equiv.swap 0 1) (fun _ => true) h.1
      fun σ => h.swap_diagonal σ _
  · refine centered_of_odd hc (Equiv.refl _) ![false, true, true] h.1 fun σ => ?_
    rw [h.sign_character]
    norm_num [direction]

/-- Opposite mirror characters force the cross moment to vanish. -/
theorem Admissible.cross_integral_zero (hX : Admissible .diagonal X)
    (hY : Admissible .shear Y) (hc : HasCubicSymmetry ν) :
    (∫ σ, X σ * Y σ ∂ν.toMeasure) = 0 := by
  refine centered_of_odd (X := fun σ => X σ * Y σ) hc (Equiv.refl _) ![false, true, true]
    (hX.1.mul hY.1) fun σ => ?_
  rw [hX.sign_character, hY.sign_character]
  norm_num [direction]

theorem Admissible.integral_free (h : Admissible c X) (hν : IsFreeBoundaryState betaChi ν) :
    (∫ σ, X σ ∂ν.toMeasure) = 0 :=
  h.integral_zero (Threshold.reflected hν).1.cubic

theorem Admissible.integral_orbitSum (h : Admissible c X) (hc : HasCubicSymmetry ν)
    (A : Tensor) : (∫ σ, orbitSum A c X σ ∂ν.toMeasure) = 0 := by
  simp only [orbitSum]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun k _ => by
      rw [integral_const_mul, integral_signedPermutation hc _ _ h.1, h.integral_zero hc, mul_zero]
  · intro k _
    exact (((IsBoundedObservable.of_admissible h).reindex _).smul _).integrable ν

theorem integral_readPart (hc : HasCubicSymmetry ν) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (a : Spacing) (k : ℕ) (A : Tensor) (hA : A.IsSymm) (c : Part)
    (W : Width) : (∫ σ, readPart Δ B z D a k A c W σ ∂ν.toMeasure) = 0 := by
  rw [readPart_orbit Δ B z D a k A hA c W]
  exact (admissible_readPart_polarization Δ B z D a k c W).integral_orbitSum hc A

theorem integral_readTensor (hc : HasCubicSymmetry ν) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (a : Spacing) (k : ℕ) (A : Tensor) (hA : A.IsSymm) (W : Part → Width) :
    (∫ σ, readTensor Δ B z D a k A W σ ∂ν.toMeasure) = 0 := by
  have hi (c : Part) := (IsBoundedObservable.of_continuous
    (readPart_continuous Δ B z D a k A c (W c))).integrable ν
  simp only [readTensor, Pi.add_apply]
  rw [integral_add (hi .diagonal) (hi .shear), integral_readPart hc Δ B z D a k A hA,
    integral_readPart hc Δ B z D a k A hA, zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
