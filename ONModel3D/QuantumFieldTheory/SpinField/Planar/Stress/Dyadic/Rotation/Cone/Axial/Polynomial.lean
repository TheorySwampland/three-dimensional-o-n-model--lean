module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Test

/-! Equality of the character moments implies equality for every
continuous real cutoff of the transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Data

open scoped Polynomial
open Polynomial (eval C X)

variable {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] {D : Data α} {E : Data β}

def Same (D : Data α) (E : Data β) : Prop := ∀ j,
  (∫ x, D.phase j x * D.density x ∂D.μ) = ∫ y, E.phase j y * E.density y ∂E.μ

theorem Same.polynomial (h : Same D E) (P : ℝ[X]) :
    ∀ j, D.test (fun x => P.eval x) j = E.test (fun x => P.eval x) j := by
  induction P using Polynomial.induction_on with
  | C a =>
    intro j
    simp only [Polynomial.eval_C, test_const, h j]
  | add p q hp hq =>
    intro j
    simp only [Polynomial.eval_add, D.test_add p.continuous q.continuous, E.test_add p.continuous q.continuous, hp j, hq j]
  | monomial n a ih =>
    let p : ℝ[X] := C a * X^n
    intro j
    have he : (fun x => (C a * X^(n+1)).eval x) = fun x : ℝ => p.eval x * x := by
      funext x
      rw [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X]
    rw [he, test_mul _ p.continuous, test_mul _ p.continuous]
    exact congrArg₂ (fun x y : ℂ => (x+y)/2) (ih _) (ih _)

theorem Same.test_eq (h : Same D E) {f : ℝ → ℝ} (hf : Continuous f) (j : ℤ) :
    D.test f j = E.test f j := by
  have ht : Tendsto (fun ε : ℝ =>
      ε * (∫ x, ‖D.density x‖ ∂D.μ) + ε * (∫ y, ‖E.density y‖ ∂E.μ))
      (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using
      (h₀.mul_const (∫ x, ‖D.density x‖ ∂D.μ)).add
        (h₀.mul_const (∫ y, ‖E.density y‖ ∂E.μ))
  rw [← dist_eq_zero]
  refine le_antisymm ?_ dist_nonneg
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
  have hb (x) (hx : x ∈ Icc (-1:ℝ) 1) := (hP x hx).le
  refine (dist_triangle _ (D.test (fun x => P.eval x) j) _).trans ?_
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  exact add_le_add (D.test_bound P.continuous hf j ε hb)
    (by rw [h.polynomial]; exact E.test_bound P.continuous hf j ε hb)

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
