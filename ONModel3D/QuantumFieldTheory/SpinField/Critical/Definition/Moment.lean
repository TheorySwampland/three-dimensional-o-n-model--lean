module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice

/-! Component tests of the same vector field and the full Euclidean moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.Foundation

variable {N : ℕ+}

/-- A real scalar spacetime test. -/
abbrev RealTest : Type := SchwartzMap (Point 2) ℝ

/-- Couple a scalar test to just the indicated spin component. -/
def componentTest (i : Fin N) (f : RealTest) : SpinTest N :=
  SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))) f

@[simp] theorem componentTest_apply (i : Fin N) (f : RealTest) (x : Point 2) :
    componentTest i f x = f x • EuclideanSpace.single i (1 : ℝ) := rfl

/-- Full moments, including the coincidence diagonals, for each ordered
list of internal components. -/
abbrev MomentFamily (N : ℕ+) : Type :=
  (n : ℕ) → (Fin n → Fin N) → Test 2 n →L[ℂ] ℂ

/-- Product tests recover the mixed moments of a single vector-valued law. -/
def RepresentsMoments (μ : FieldLaw N) (S : MomentFamily N) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N) (f : Fin n → RealTest),
    let g := fun i => componentTest (l i) (f i)
    Integrable (fun ω : Field N => ∏ i, ω (g i)) μ.toMeasure ∧
    ∃ t : Test 2 n, (∀ x, t x = (∏ i, f i (x i) : ℝ)) ∧
      S n l t = (mixedMoment μ g : ℂ)

/-- Each nonzero real probe has positive variance in each component.
The centering condition also applies to arbitrary vector tests. -/
def IsNondegenerate (μ : FieldLaw N) : Prop :=
  (∀ f : SpinTest N, (∫ ω : Field N, ω f ∂μ.toMeasure) = 0) ∧
  ∀ (i : Fin N) (f : RealTest), f ≠ 0 →
    0 < ∫ ω : Field N, (ω (componentTest i f)) ^ 2 ∂μ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
