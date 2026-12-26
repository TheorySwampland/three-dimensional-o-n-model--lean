module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Window.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! Closed half-plane inequalities for finitely supported windows.
Projecting a window onto the periodic torus can identify sites and still
preserves its sign. Each finite table converges in the same boundary state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

open Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay
open scoped Topology

/-- Both signs of the additional window are allowed at every boundary
temperature. No denominator is divided out in the limiting argument. -/
theorem boundary_window {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : StatisticalMechanics.PhaseDiagram.Threshold.BoundaryState β ν)
    {i j : Fin N} (hij : i ≠ j) :
    HalfPlane (fun w : Duration.Window => 0 ≤ w)
      (fun p n => (Duration.windowed i j ν p n : ℂ)) := by
  classical
  let F (k : ℕ) : Data Duration.Window := fun p n =>
    Product.table Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (p.map (Duration.push (dyadicProjection k))) (n.map (Duration.push (dyadicProjection k)))
  refine HalfPlane.of_tendsto (F := F) (L := atTop) (Eventually.of_forall fun k => ?_) ?_
  · exact (graph_window (u := Prod.fst) (v := torusTarget (dyadicProjection k))
      hij (J := fun _ => β) (fun _ => h.pos.le)).pull (Duration.push (dyadicProjection k))
        (fun _ hw => Duration.push_nonneg _ hw)
  · intro p n _ _
    simpa only [F, Multiset.map_coe, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (Duration.tendsto_table (i := i) (j := j) h p n)

/-- The planar free state at the susceptibility threshold with arbitrary
nonnegative lattice windows and arbitrary fixed lists of either charge. -/
theorem window {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    HalfPlane (fun f : Duration.Window => 0 ≤ f)
      (fun p n => (Duration.windowed 0 1 ν p n : ℂ)) :=
  boundary_window (NonGaussian.Threshold.state_of_free hν) (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
