module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Adjoint
public import UniqueCFT.Entropy.Mutual.Definition
import UniqueCFT.Entropy.SSA.Trace

/-! Test each marginal against a matrix unit. Unitality leaves the
other leg unchanged, so the product of the marginals is transported
by the very same tensor channel as the joint state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix UniqueCFT.Entropy
open scoped Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

private theorem matrix_eq {P Q : Matrix A A ℝ}
    (h : ∀ X : Matrix A A ℝ, (P * X).trace = (Q * X).trace) : P = Q := by
  ext i j
  have he := h (Matrix.of (fun k l => if k = j then if l = i then 1 else 0 else 0))
  simpa [Matrix.trace,Matrix.mul_apply,mul_ite] using he

theorem product (c : Channel A B) (d : Channel C D)
    (ρ : Matrix (A × C) (A × C) ℝ) :
    Mutual.product ((c.tensor d).map ρ) = (c.tensor d).map (Mutual.product ρ) := by
  have hr : traceRight ((c.tensor d).map ρ) = c.map (traceRight ρ) := by
    apply matrix_eq
    intro x
    rw [← trace_mul_kronecker_one,map_adjoint,pull_tensor,pull_one,
      trace_mul_kronecker_one,map_adjoint]
  have hl : traceLeft ((c.tensor d).map ρ) = d.map (traceLeft ρ) := by
    apply matrix_eq
    intro x
    rw [← traceLeft_mul_one_kronecker,trace_traceLeft,map_adjoint,pull_tensor,pull_one,
      ← trace_traceLeft,traceLeft_mul_one_kronecker,map_adjoint]
  rw [Mutual.product,Mutual.product,hr,hl,map_tensor]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
