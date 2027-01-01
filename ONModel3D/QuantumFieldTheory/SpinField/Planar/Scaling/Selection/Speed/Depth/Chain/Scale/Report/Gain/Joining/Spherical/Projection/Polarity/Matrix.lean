module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The action on template coefficients and its transpose on measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged bandTurn)
open Mark (negative)
open scoped Classical RealInnerProductSpace

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))

def entry (i j : κ) := ⟪e i,bandTurn s.system s.orthogonal (1,negative) (e j)⟫

def V : Module.End ℝ (κ → ℝ) where
  toFun y i := ∑ j, entry s e i j * y j
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a y := by ext; simp [Finset.mul_sum,mul_left_comm]

def U : Module.End ℝ (κ → ℝ) where
  toFun y i := ∑ j, entry s e j i * y j
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a y := by ext; simp [Finset.mul_sum,mul_left_comm]

theorem V_apply (y : κ → ℝ) (i : κ) :
    V s e y i = ∑ j, entry s e i j * y j := rfl

theorem U_apply (y : κ → ℝ) (i : κ) :
    U s e y i = ∑ j, entry s e j i * y j := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
