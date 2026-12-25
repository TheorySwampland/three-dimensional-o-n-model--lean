module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.SignForm

/-! The signs of the deficit for a boundary state, traceaxis/exchange.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State

open MeasureTheory Filter
open Duration (Window push_nonneg)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The deficit is nonnegative for a base window of arbitrary signs. -/
theorem deficit_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (x : Window) {f g : Window}
    (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ deficit i j ν x f g :=
  ge_of_tendsto (deficit_limit h x f g) (Eventually.of_forall fun _ =>
    Graph.deficit_nonneg hij (fun _ => h.pos.le) _ (push_nonneg _ hf) (push_nonneg _ hg))

/-- The deficit is positive semidefinite for a nonnegative base window. -/
theorem deficit_self_nonneg (h : BoundaryState β ν) (hij : i ≠ j) {p : Window} (hp : 0 ≤ p)
    (x : Window) : 0 ≤ deficit i j ν p x x :=
  ge_of_tendsto (deficit_limit h p x x) (Eventually.of_forall fun _ =>
    Graph.deficit_self_nonneg hij (fun _ => h.pos.le) (push_nonneg _ hp) _)

/-- The Cauchy inequality of the deficit. -/
theorem deficit_sq_le (h : BoundaryState β ν) (hij : i ≠ j) {p : Window} (hp : 0 ≤ p)
    (x y : Window) :
    deficit i j ν p x y ^ 2 ≤ deficit i j ν p x x * deficit i j ν p y y :=
  le_of_tendsto_of_tendsto' ((deficit_limit h p x y).pow 2)
    ((deficit_limit h p x x).mul (deficit_limit h p y y)) fun _ =>
    Graph.deficit_sq_le hij (fun _ => h.pos.le) (push_nonneg _ hp) _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.State
end
