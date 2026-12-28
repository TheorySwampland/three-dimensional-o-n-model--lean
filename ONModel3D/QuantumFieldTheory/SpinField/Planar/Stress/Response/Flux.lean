module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Remainder

/-! The local Ward expansion at a root cell. Every coefficient is expressed
in the labelled sensor basis. The strain is evaluated at the root, with
the parity and the orders of the other two terms given separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix
open Mesh


theorem close {n : ℕ} {o : Point 2} {x : Fin n → Point 2} {r : ℝ} (hr : r ≤ 1/4)
    (hx : ∀ i, ‖x i - o‖ ≤ r) (i j : Fin n) : radius (x i - x j) ≤ 1 := by
  have hd := (edge_le (hx i) (hx j)).trans (show 2 * r ≤ 1/2 from by linarith)
  refine (Real.sqrt_le_iff).mpr ⟨zero_le_one, ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => show
    ((x i - x j) k) ^ 2 ≤ (1/2 : ℝ) ^ 2 from ?_)).trans ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Chain.coord _ _).trans hd) _
  · norm_num

theorem coefficient_expansion (u : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : Point 2) (r : ℝ), 0 ≤ r → r ≤ 1/4 →
      ∀ (n : ℕ) (x : Fin n → Point 2), (∀ i, ‖x i - o‖ ≤ r) →
      ∀ b : Fin n → Chain.Label,
      let q := term (quadratic (field (velocity u.stream)) o) n
      let e := term (remainder (field (velocity u.stream)) o) n
      coefficient u.stream n x b = Chain.weight n (strain (velocity u.stream) o) x b +
        q x b + e x b ∧
      |q x b| ≤ C * r ^ (1 + Chain.steps b) ∧
      |e x b| ≤ C * r ^ (2 + Chain.steps b) ∧
      q (mirror o ∘ x) b = -(∏ i, parity (b i)) * q x b := by
  obtain ⟨K, hK⟩ := regular_stream u
  have h := hK.pos
  exact ⟨50000 * (24 * K), by positivity, fun o r hr hr' n x hx b =>
    ⟨coefficient_split u.stream o (close hr' hx) b,
      (hK.quadratic_bound o hr).coefficient (by positivity) hr n hx b,
      (hK.remainder_bound o hr).coefficient (by positivity) hr n hx b,
      quadratic_odd (field_smooth _) o n x b⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
