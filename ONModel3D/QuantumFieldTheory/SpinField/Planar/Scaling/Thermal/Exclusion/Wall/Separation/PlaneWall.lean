module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.BoxMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Half

/-! An observation in a bounded moving rectangle high above the support
of a signed source. The entire horizontal plane can serve as the
retained layer, independently of the observation rectangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {V : Set (Point 2)} {A B C : ℕ → Set Site} {δ : ℝ} {Z : ι → Reading}
open Block.Unit (Moving)
open Stress.Fixed.Gap.Report renaming Test → TestBound


open StatisticalMechanics Stiffness.Markov

variable {q : Fin 3} {k : ℕ → ℤ} {M : ℝ}

theorem WeakZero.plane (hw : WeakZero h l j W)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (A (j i)))
    (ha : Moving V (Window.mesh h) A) (hu : ∀ᶠ i in l, A (j i) ⊆ upper q (k (j i)))
    (hδ : 0 < δ) (hz : ∀ᶠ n in atTop, ∀ x ∈ A n, ∀ y ∈ level q (k n),
      δ ≤ (Window.mesh h n).val * ‖x-y‖)
    (hx : ∀ᶠ i in l, Stress.Fixed.IsBoundedObservable (Z i) ∧
      DependsOn (Z i) (lower q (k (j i))))
    (he : ∀ᶠ i in l, Integrable (fun σ => predictOld (level q (k (j i))) (Z i) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (level q (k (j i))) (Z i) σ ^ 2 ∂vacuum) ≤ M) :
    Tendsto (fun i => ∫ σ, Z i σ * W i σ ∂vacuum) l (𝓝 0) := by
  refine hw.second (C := fun n => lower q (k n)) hQ hν hS hj hm hb hd ha hδ hz ?_ ?_ he
  · exact hu.mono fun i hi =>
      ⟨reset_lower _ _,fun _ hs => le_antisymm hs.2 (hi hs.1)⟩
  exact hx.mono fun _ hi =>
    ⟨hi.1.1,hi.1.integrable Detection.Positive.Transfer.law,hi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
