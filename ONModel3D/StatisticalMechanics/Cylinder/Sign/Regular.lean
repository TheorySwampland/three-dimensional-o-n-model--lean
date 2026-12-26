module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Action
import Mathlib.Tactic

/-! Continuity and invariance under independent changes of the hidden signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (Blind flip flip_hidden abs_unit)

variable [AddCommGroup T] [Fintype T] [DecidableEq T] {β h : ℝ} {p : Site →+ T}

theorem continuous_field (i : T) : Continuous (fun σ : T → Spin N => field β p h σ i) :=
  (continuous_m i).comp continuous_axis

theorem continuous_conduct (i j : T) : Continuous (fun σ : T → Spin N => conduct β p h σ i j) :=
  (continuous_M i j).comp continuous_axis

theorem abs_axis_flip (ε : I → ℤˣ) (σ : I → Spin N) :
    (fun i => |extend (axis (flip 0 ε σ)) i|) = fun i => |extend (axis σ) i| := by
  funext j
  rcases j with _ | j
  · rfl
  simp [extend, axis, flip_hidden, abs_mul, abs_unit]

theorem blind_field (i : T) : Blind (0:Fin N) (fun σ => field β p h σ i) := by
  intro ε σ
  dsimp only
  unfold field m first mass Wick.pair Wick.partition
  rw [← Wick.average_abs _ (extend (axis (flip 0 ε σ))),
    ← Wick.average_abs _ (extend (axis (flip 0 ε σ))), abs_axis_flip,
    Wick.average_abs, Wick.average_abs]

theorem blind_conduct (i j : T) : Blind (0:Fin N) (fun σ => conduct β p h σ i j) := by
  intro ε σ
  dsimp only
  unfold conduct M entry mass Wick.partition
  rw [← Wick.four_abs _ _ _ _ (extend (axis (flip 0 ε σ))),
    ← Wick.average_abs _ (extend (axis (flip 0 ε σ))), abs_axis_flip,
    Wick.four_abs, Wick.average_abs]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
