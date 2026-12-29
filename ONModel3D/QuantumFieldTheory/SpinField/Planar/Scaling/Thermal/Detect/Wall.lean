module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel

/-! Predictions on the wall of a cube in a larger free cube, at an
arbitrary coupling, and the update of one translated cube in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.LayerBridge.Exterior
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X H : Observable} {x : Site}

def freeCube (β : ℝ) (n : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw β (box (4 * n)) 0 (exterior 0)

/-- First absolute moment of the update of the strict interior. -/
def prediction (β : ℝ) (X : Observable) (n : ℕ) : ℝ :=
  ∫ σ, |gibbsAverage β (box (n - 1)) X σ| ∂(freeCube β n).toMeasure

theorem prediction_wall (_ : Measurable X) (r : ℕ) :
    prediction β X r = ∫ σ, |gibbsAverage β (box (r - 1)) X σ| ∂(freeCube β r).toMeasure :=
  rfl

theorem prediction_nonneg (X : Observable) (n : ℕ) : 0 ≤ prediction β X n :=
  integral_nonneg fun _ => abs_nonneg _

theorem freeCube_interior {r n : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    neighborhood (box r) ⊆ box (4 * n) :=
  (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))

theorem gibbsAverage_tower {B Ω : Finset Site} (h : B ⊆ Ω) (hX : IsBoundedObservable X) :
    gibbsAverage β Ω (gibbsAverage β B X) = gibbsAverage β Ω X := by
  funext σ
  exact ((updates_kernel β h σ).integral (hX.integrable _)).symm

theorem wall_dependsOn (hr : 0 < r) (hX : Measurable X)
    (hs : DependsOn X (box r : Set Site)) :
    DependsOn (gibbsAverage β (box (r - 1)) X) (cubeWall r : Set Site) := by
  apply (gibbsAverage_dependsOn hX hs _).mono
  exact Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
    (Finset.union_subset (Finset.Subset.refl _) <|
      (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))) (Finset.Subset.refl _))

theorem integral_translate_mul (hν : Row β ν) (x : Site)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H) :
    (∫ σ, X (moveSpin x σ) * H σ ∂ν.toMeasure) =
      ∫ σ, X σ * H (moveSpin (-x) σ) ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) : moveSpin (-x) (moveSpin x σ) = σ := by
    funext y
    simp [moveSpin, ← add_assoc]
  simpa only [he] using hν.integral_translate x (hX.mul (hH.translate (-x))).1

/-- Resampling a translated strict interior is exact in an exterior pairing. -/
theorem integral_wall_mul (hν : Row β ν) (x : Site)
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H)
    (he : DependsOn H {u | u - x ∉ box (r - 1)}) :
    (∫ σ, X (moveSpin x σ) * H σ ∂ν.toMeasure) =
      ∫ σ, gibbsAverage β (box (r - 1)) X (moveSpin x σ) * H σ ∂ν.toMeasure := by
  rw [integral_translate_mul hν x hX hH,integral_translate_mul hν x (bounded_update hX _) hH]
  symm
  apply integral_gibbsAverage_mul hν.gibbs hX (hH.translate (-x))
  intro σ η
  apply he
  intro u hu
  have ha : -x + u ∉ box (r - 1) := by
    rw [← sub_eq_neg_add]
    exact hu
  simp only [moveSpin,fillRegion,dite_eq_right ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
