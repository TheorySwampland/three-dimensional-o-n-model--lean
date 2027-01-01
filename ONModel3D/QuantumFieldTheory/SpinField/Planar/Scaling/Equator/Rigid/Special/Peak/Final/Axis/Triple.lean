module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Line
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The three coordinate slices use the same ordered triple as the product volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis

open QFTInfra.Foundation (Point)
open MeasureTheory Set Filter Metric
open scoped Topology

variable {μ : Measure (Point 2)} {D : Fin 7 → Point 2 → Point 2 → ℝ}
    {K : Point 2 → Point 2 → ℝ} {x w z : Point 2} {A : ℝ}

def triple (a b c : ℝ) : Point 2 := ![a,b,c]

theorem ext {x y : Point 2} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2) :
    x = y := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem contiguous {P : ℝ → Point 2} (h₀ : Continuous fun t => P t 0)
    (h₁ : Continuous fun t => P t 1) (h₂ : Continuous fun t => P t 2) : Continuous P := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem first (b c : ℝ) : Slice (fun a => triple a b c) 0 := by
  refine ⟨contiguous continuous_id' continuous_const continuous_const,fun _ => rfl,?_⟩
  intro a t
  apply ext <;> simp [line,triple]

theorem middle (a c : ℝ) : Slice (fun b => triple a b c) 1 := by
  refine ⟨contiguous continuous_const continuous_id' continuous_const,fun _ => rfl,?_⟩
  intro b t
  apply ext <;> simp [line,triple]

theorem last (a b : ℝ) : Slice (fun c => triple a b c) 2 := by
  refine ⟨contiguous continuous_const continuous_const continuous_id',fun _ => rfl,?_⟩
  intro c t
  apply ext <;> simp [line,triple]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis
end
