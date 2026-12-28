module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Motion.Central

/-! Test every small retained report table with the whole original
magnetic word. Its order can be arbitrary and its centering does
not affect the admissible table size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Chain.Marked (Setting)
open Response.Probe (MotionAt Bounds)

variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {n m L : ℕ}
    {h D : ℝ} {N : Nets} {b : Bool} {w : Nets.Sample} {Q : ℝ}
    {x : Fin m → Point 2}

theorem rates (s : Setting ν W z N.k n h D L) :
    32 ≤ rate W N.k * L ∧ budget W N.k ≤ L := by
  refine ⟨?_, max_le s.schedule.budget s.radial_schedule.budget⟩
  unfold rate
  rcases le_total (Signal.rate (Grid.Net.variancePrice W N.k)) (Signal.rate radialPrice) with ht | ht
  · rw [min_eq_left ht]
    exact s.schedule.rate
  · rw [min_eq_right ht]
    exact s.radial_schedule.rate

theorem table_bounds (s : Setting ν W z N.k n h D L) (w : Nets.Sample) (Q : ℝ)
    (b : Bool) (x : Fin m → Point 2) :
    Bounds ν h (rate W N.k) (budget W N.k) (table N b w W ν z n h Q x) :=
  bounds s.schedule.control.free s.lattice s.fraction s.span_large s.bounded W N b w Q x

theorem weighted (s : Setting ν W z N.k n h D L)
    (hℓ : N.length b = n * h) (hp : Positioned N b w n L Q x)
    {J : Type} [Fintype J] {U : Grid.Table J} {u : J ↪ Grid.Net.Index N.k Q ⊕ Fin m}
    {i : Grid.Net.Index N.k Q ⊕ Fin m} {R : ℝ}
    (hu : Trim {table N b w W ν z n h Q x with root := i} U u R)
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ L) (hv : MotionAt L)
    (l : Fin m → Fin 2) (c : ℝ) :
    Weighted ν (table N b w W ν z n h Q x) U u (marks _ l) c
      (motionPrice (rate W N.k) (budget W N.k) c m L) :=
  weighted_of_prepared (reads s hℓ hp) (prepared s hℓ hp) (table_bounds s w Q b x)
    hu (rate_pos ..) (one_le_budget ..) (rates s).1 (rates s).2 hm hv _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
