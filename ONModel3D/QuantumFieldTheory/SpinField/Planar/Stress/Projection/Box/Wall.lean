module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# Conditioning one translated box on its wall

Stationarity transports the update back to the origin. The old interior
is then resampled using exactly the Gibbs kernel in the definition of
`prediction`. External observables are left untouched.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics (free_isGibbs)
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν out : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X H : Observable} {x : Site} {C : ℝ}

theorem wall_dependsOn (hr : 0 < r) (hX : Measurable X)
    (hs : DependsOn X (box r : Set Site)) :
    DependsOn (gibbsAverage (box (r - 1)) X) (cubeWall r : Set Site) := by
  apply (gibbsAverage_dependsOn hX hs _).mono
  exact Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
    (Finset.union_subset (Finset.Subset.refl _) <|
      (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))) (Finset.Subset.refl _))

theorem prediction_wall (hX : Measurable X) (r : ℕ) :
    prediction X r =
      ∫ σ, |gibbsAverage (box (r - 1)) X σ| ∂(freeCube r).toMeasure :=
  prediction_eq_integral hX r

/-- Move the spectator, instead of moving the finite-volume Gibbs law. -/
theorem integral_translate_mul (hν : IsFreeBoundaryState betaChi ν) (x : Site)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H) :
    (∫ σ, X (translate x σ) * H σ ∂ν.toMeasure) =
      ∫ σ, X σ * H (translate (-x) σ) ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) : translate (-x) (translate x σ) = σ := by
    funext y
    simp [translate, ← add_assoc]
  simpa only [he] using
    (integral_translate hν x (hX.mul (hH.translate (-x))).1)

/-- Resampling a translated strict interior is exact in an exterior pairing. -/
theorem integral_wall_mul (hν : IsFreeBoundaryState betaChi ν) (x : Site)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H)
    (he : DependsOn H {u | u - x ∉ box (r - 1)}) :
    (∫ σ, X (translate x σ) * H σ ∂ν.toMeasure) =
      ∫ σ, gibbsAverage (box (r - 1)) X (translate x σ) * H σ ∂ν.toMeasure := by
  rw [integral_translate_mul hν x hX hH, integral_translate_mul hν x (hX.gibbsAverage _) hH]
  symm
  apply integral_gibbsAverage_mul (free_isGibbs hν) hX (hH.translate (-x))
  intro σ η
  apply he
  intro u hu
  have ha : -x + u ∉ box (r - 1) := by
    rw [← sub_eq_neg_add]
    exact hu
  simp only [translate, fillRegion, dite_eq_right ha]

/-- The linear estimate for a signed exterior observable. Only the
comparison of nonnegative wall and exterior tests remains. -/
theorem ExteriorWallBound.estimate (hw : ExteriorWallBound ν out x r C)
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hH : IsBoundedObservable H) (he : DependsOn H {u | u - x ∉ box (8 * r)}) :
    |∫ σ, X (translate x σ) * H σ ∂ν.toMeasure| ≤
      C * prediction X r * ∫ σ, |H σ| ∂out.toMeasure := by
  have he' : DependsOn H {u | u - x ∉ box (r - 1)} :=
    by
      apply he.mono
      intro u hu ha
      exact hu (Cut.box_subset (by omega) ha)
  rw [integral_wall_mul hν x hX hH he', prediction_wall hX.1]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact hw _ _ (hX.gibbsAverage _) (wall_dependsOn hr hX.1 hs) hH he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
