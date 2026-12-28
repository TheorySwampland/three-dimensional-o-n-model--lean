module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow

/-!
# Upper and lower estimates for a radial contraction

The upper estimate is tested on a family of fixed vectors. Only its
exponential rate is shared by all choices of the vectors. The lower
estimate is the tested semigroup inequality on a candidate spectral band.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {X : Type*} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- Determinants of the pairings after a fixed initial contraction and
n additional contractions by the common ratio b. -/
def Upper (F : X → Space G Δ) (a b : ℝ) (rate : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → X), ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
    |(Matrix.of fun i j =>
      ⟪F (f i), flow G Δ (a * b^n) (F (f j))⟫_ℝ).det| ≤ D * (rate k)^n

/-- Testing against a vector with energy at most p. No finite rank or
closedness assumption on the band occurs here. -/
def Lower (V : Submodule ℝ (Space G Δ)) (p : ℝ) : Prop :=
  ∀ v ∈ V, ∀ t : ℝ, UnitRadius t → ∀ f : Space G Δ,
    |⟪v,f⟫_ℝ| ≤ ‖v‖ * t^(-p) * ‖flow G Δ t f‖

/-- All point words in the punctured unit ball have dense linear span. -/
theorem dense_point (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) :
    Dense (Submodule.span ℝ (Set.range (vector G Δ)) : Set (Space G Δ)) := by
  apply Dense.mono _ (dense_lift G Δ)
  rintro _ ⟨q,rfl⟩
  rw [← lin_vector,lin_combine]
  exact Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
