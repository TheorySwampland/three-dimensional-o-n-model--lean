module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux

/-! On a cluster of diameter at most one the matrix potential has
the same strain, quadratic and remainder decomposition as the
untruncated triangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress QFTInfra.Foundation Filter
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Flux (field rigid term quadratic remainder
  triangle coefficient_congr decompose_rigid decompose_flux Flat)

variable {n : ℕ} {x : Fin n → Point 2} {o a : Point 2} {r : ℝ}

def coefficient (A : Potential) :=
  Chain.coefficient (rigid (field (velocity A))) (boundary A)

theorem coefficient_near (A : Potential) (h : ∀ i j, radius (x i - x j) ≤ 1)
    (b : Fin n → Chain.Label) : coefficient A n x b = term (field (velocity A)) n x b :=
  coefficient_congr (fun _ => rfl)
    (fun i j k => boundary_eq_triangle A _ _ _ (h i j) (h i k) (h j k)) b

theorem coefficient_split (A : Potential) (o : Point 2)
    (h : ∀ i j, radius (x i - x j) ≤ 1) (b : Fin n → Chain.Label) :
    coefficient A n x b = Chain.weight n (strain (velocity A) o) x b +
      term (quadratic (field (velocity A)) o) n x b +
      term (remainder (field (velocity A)) o) n x b := by
  rw [coefficient_near A h]
  unfold term
  rw [decompose_rigid (velocity A) o, decompose_flux (velocity A) o,
    Chain.coefficient_add, Chain.coefficient_add, Chain.coefficient_add,
    Chain.coefficient_rigid, zero_add, Chain.coefficient_affine]

theorem all_zero {A : Potential} (h : Flat (field (velocity A)) o r a)
    (hr : 0 ≤ r) (hx : ∀ i, ‖x i-o‖ ≤ r) (hd : ∀ i j, radius (x i - x j) ≤ 1)
    (b : Fin n → Chain.Label) :
    coefficient A n x b = 0 ∧ Chain.weight n (strain (velocity A) o) x b = 0 ∧
      term (quadratic (field (velocity A)) o) n x b = 0 ∧
      term (remainder (field (velocity A)) o) n x b = 0 := by
  have hq : Flat (quadratic (field (velocity A)) o) o r 0 := by
    rw [h.quadratic_zero hr]
    exact fun _ _ => EventuallyEq.rfl
  have hc := (coefficient_near A hd b).trans (h.term_zero hx b)
  have he := (h.remainder_flat hr).term_zero hx b
  have hq₀ := hq.term_zero hx b
  refine ⟨hc,?_,hq₀,he⟩
  rwa [coefficient_split A o hd b,hq₀,he,add_zero,add_zero] at hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
