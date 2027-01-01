module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Calibration
import Mathlib.Tactic.Ring

/-! The source uses one exponential generating series over every color assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest componentTest)
open Critical.Interaction (Kernel)
open scoped Topology

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}

def density (K : Kernel 2) (f : Fin n → SpinTest 2) (c : Fin n → Fin 2) (x : Config 2 n) :=
  K n c x * ∏ i, f i (x i) (c i)

def mixed (K : Kernel 2) (f : Fin n → SpinTest 2) :=
  ∑ c : Fin n → Fin 2, ∫ x, density K f c x

def diagonal (K : Kernel 2) (f : SpinTest 2) (n : ℕ) :=
  mixed K (fun _ : Fin n => f)

def generate (K : Kernel 2) (f : SpinTest 2) :=
  ∑' n : ℕ, (n.factorial:ℝ)⁻¹ * diagonal K f n

theorem diagonal_smul (K : Kernel 2) (f : SpinTest 2) (n : ℕ) (t : ℝ) :
    diagonal K (t • f) n = t^n * diagonal K f n := by
  have he (c : Fin n → Fin 2) (x : Config 2 n) :
      density K (fun _ => t • f) c x = t^n * density K (fun _ => f) c x := by
    change K n c x * (∏ i, t * f (x i) (c i)) = _
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      mul_left_comm]
    rfl
  simp only [diagonal,mixed,he,integral_const_mul,Finset.mul_sum]

theorem line_eq (K : Kernel 2) (f : SpinTest 2) (t : ℝ) :
    Reference.line (generate K) f t =
      ∑' n : ℕ, t^n * ((n.factorial:ℝ)⁻¹ * diagonal K f n) := by
  rw [Reference.line,generate]
  refine tsum_congr fun n => ?_
  rw [diagonal_smul,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
