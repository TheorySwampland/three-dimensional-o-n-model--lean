module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Rotor
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! The inhomogeneous field as edges to a single ghost vertex, with physical
jump rates unchanged by the extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

namespace Rotor

variable {V E : Type} (R : Rotor V E)

/-- The physical graph without the field. -/
def base : Bridge.Graph V E := ⟨R.u, R.v, R.J, R.ferro⟩

/-- The added vertex at which every field edge ends. -/
def graph : Bridge.Graph (Option V) (E ⊕ V) where
  left := Sum.elim (some ∘ R.u) some
  right := Sum.elim (some ∘ R.v) (fun _ => none)
  coupling := R.rate
  nonneg := R.rate_nonneg

/-- Extend the table of squared radii by the unweakened field vertex. -/
def extend (q : V → ℝ) : Option V → ℝ
  | .none => 1
  | .some x => q x

@[simp] theorem extend_none (q : V → ℝ) : extend q none = 1 := rfl

@[simp] theorem extend_some (q : V → ℝ) (x : V) : extend q (some x) = q x := rfl

@[simp] theorem extend_one : extend (1 : V → ℝ) = 1 := by funext x; cases x <;> rfl

theorem extend_mono : Monotone (extend (V := V)) := by
  rintro q r h (_ | x)
  · exact le_rfl
  exact h x

theorem extend_nonneg {q : V → ℝ} (hq : 0 ≤ q) : 0 ≤ extend q := by
  rintro (_ | x)
  · exact zero_le_one
  exact hq x

theorem continuous_extend : Continuous (extend (V := V)) := by
  refine continuous_pi ?_
  rintro (_ | x)
  · exact continuous_const
  exact continuous_apply x

variable [DecidableEq V]

theorem extend_update (q : V → ℝ) (x : V) (t : ℝ) :
    extend (Function.update q x t) = Function.update (extend q) (some x) t := by
  funext a
  cases a with
  | none => simp
  | some y => by_cases h : y = x <;> simp [h]

variable [Fintype E] [Fintype V]

theorem jump_some (x y : V) : R.graph.jump (some x) (some y) = R.base.jump x y := by
  rw [Prediction.jump_sum, Prediction.jump_sum, Fintype.sum_sum_type]
  simp [graph, base, rate]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1

theorem jump_none (x : V) : R.graph.jump (some x) none = R.f x / 2 := by
  rw [Prediction.jump_sum, Fintype.sum_sum_type]
  simp [graph, rate]

theorem jump_split (x : V) (F : Option V → ℝ) :
    (∑ a, R.graph.jump (some x) a * F a) =
      R.f x / 2 * F none + ∑ y, R.base.jump x y * F (some y) := by
  rw [Fintype.sum_option]
  simp only [jump_some, jump_none]

theorem jump_limit {L : ℝ} (h : R.Limited L) (x : V) :
    (∑ a, R.graph.jump (some x) a) ≤ L := by
  rw [Fintype.sum_option, jump_none, add_comm]
  simp only [jump_some]
  rw [Bridge.Graph.sum_jump]
  refine le_trans (add_le_add ?_ (half_le_self (R.field x))) (h x)
  refine Finset.sum_le_sum fun e _ => ?_
  have hJ := R.ferro e
  simp only [base]
  by_cases hu : R.u e = x <;> by_cases hv : R.v e = x <;> simp [hu, hv] <;> linarith

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
