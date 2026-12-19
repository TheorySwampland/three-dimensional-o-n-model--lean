module

public import ONModel3D.Definition
public import QFTInfra.Foundation.TestFunction

/-! Joint tests, the strong Schwartz dual and convergence of all spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- One test can couple to all N components of the spin. -/
abbrev SpinTest (N : ℕ+) : Type := SchwartzMap (Point 2) (SpinSpace N)

/-- Real vector-valued tempered fields, with uniform convergence on bounded test sets. -/
abbrev Field (N : ℕ+) : Type := StrongDual ℝ (SpinTest N)

instance (N : ℕ+) : MeasurableSpace (Field N) := borel (Field N)
instance (N : ℕ+) : BorelSpace (Field N) := ⟨rfl⟩

/-- Joint probability law on the strong dual of vector-valued Schwartz tests. -/
abbrev FieldLaw (N : ℕ+) : Type := ProbabilityMeasure (Field N)

variable {N : ℕ+}

/-- The joint moment on a finite list of vector tests. -/
def mixedMoment (μ : FieldLaw N) {n : ℕ} (f : Fin n → SpinTest N) : ℝ :=
  ∫ ω, ∏ i, ω (f i) ∂μ.toMeasure

/-- Weak convergence in law and convergence of every mixed moment, along the
same filter. All products are integrable in the limit and at every index. -/
def HasFieldLimit {ι : Type} (l : Filter ι) (laws : ι → FieldLaw N) (μ : FieldLaw N) : Prop :=
  Tendsto laws l (𝓝 μ) ∧
  ∀ (n : ℕ) (f : Fin n → SpinTest N),
    Integrable (fun ω : Field N => ∏ i, ω (f i)) μ.toMeasure ∧
    (∀ r, Integrable (fun ω : Field N => ∏ i, ω (f i)) (laws r).toMeasure) ∧
    Tendsto (fun r => mixedMoment (laws r) f) l (𝓝 (mixedMoment μ f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField
end
