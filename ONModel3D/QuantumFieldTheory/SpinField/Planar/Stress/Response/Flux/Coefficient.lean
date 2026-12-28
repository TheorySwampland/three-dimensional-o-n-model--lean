module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Superposition

/-! From the stream function to the actual labelled coefficients of the
finite table. For every short cluster the decomposition is exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix
open Mesh


variable {n : ℕ} {x : Fin n → Point 2} {J K : Chain.Jet} {I H : Chain.Flux}

theorem coefficient_congr (hJ : ∀ i, J (x i) = K (x i))
    (hI : ∀ i j k, I (x i) (x j) (x k) = H (x i) (x j) (x k))
    (b : Fin n → Chain.Label) :
    Chain.coefficient J I n x b = Chain.coefficient K H n x b := by
  by_cases h₂ : n = 2
  · subst n
    simp only [Chain.coefficient, Chain.two, hJ]
  by_cases h₃ : n = 3
  · subst n
    simp only [Chain.coefficient, Chain.three, Chain.delta, Chain.centroidMotion, hI, hJ]
  rw [Chain.coefficient_zero h₂ h₃, Chain.coefficient_zero h₂ h₃]

/-- Exact coefficient, including the edge cutoff. -/
def coefficient (ψ : RealTest) :=
  Chain.coefficient (rigid (field (velocity ψ))) (boundary ψ)

/-- Coefficient evaluated on one homogeneous polynomial or one remainder. -/
def term (v : Point 2 → Point 2) := Chain.coefficient (rigid v) (triangle v)

theorem coefficient_near (ψ : RealTest) (h : ∀ i j, radius (x i - x j) ≤ 1)
    (b : Fin n → Chain.Label) : coefficient ψ n x b = term (field (velocity ψ)) n x b :=
  coefficient_congr (fun _ => rfl)
    (fun i j k => boundary_eq_triangle ψ _ _ _ (h i j) (h i k) (h j k)) b

/-- The whole affine contribution is the original symmetric strain chain.
The other two terms are recorded in the same global frame. -/
theorem coefficient_split (ψ : RealTest) (o : Point 2)
    (h : ∀ i j, radius (x i - x j) ≤ 1) (b : Fin n → Chain.Label) :
    coefficient ψ n x b = Chain.weight n (strain (velocity ψ) o) x b +
      term (quadratic (field (velocity ψ)) o) n x b +
      term (remainder (field (velocity ψ)) o) n x b := by
  rw [coefficient_near ψ h]
  unfold term
  rw [decompose_rigid (velocity ψ) o, decompose_flux (velocity ψ) o,
    Chain.coefficient_add, Chain.coefficient_add, Chain.coefficient_add,
    Chain.coefficient_rigid, zero_add, Chain.coefficient_affine]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
