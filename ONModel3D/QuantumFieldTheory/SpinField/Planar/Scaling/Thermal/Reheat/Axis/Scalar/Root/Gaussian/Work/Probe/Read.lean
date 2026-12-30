module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Color

/-! Match all thermal velocities to the derivatives of their assigned sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets Trim)
open Chain.Marked (Reads ordinaryPlan)
open Chain.Variation (WindowData)
open Chain (value globalProbe)
open Detect.Mesh.Chain.Marked (Setting)
open Equator.Trace.Source.Local.Report.External (Positioned table continuous_moving)

variable {β : ℝ}
variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {n m L : ℕ}
    {h D : ℝ} {N : Nets} {b : Bool} {w : Nets.Sample} {Q : ℝ}
    {x : Fin m → Point 2}

variable (s : Setting β ν W z N.k n h D L)
    (hℓ : N.length b = n * h) (hp : Positioned N b w n L Q x)

include s hℓ hp

theorem assigned_signal (i : Grid.Net.Index N.k Q ⊕ Fin m) (c : Fin 2) :
    let A := layout s b w Q x
    ((ordinaryPlan ν W N.k n L).tuned (A.template (i,c))).signal (A.entry (i,c)) =
      (table N b w W ν z n h Q x).signal (i,c) := by
  cases i with
  | inl i => exact s.ordinary_signal hℓ (hp.1 i) c
  | inr i =>
    exact initial s.schedule.control.free s.lattice s.fraction s.span_large
      (x i) c (margin s (hp.2 i) c).le

theorem assigned_first (i : Grid.Net.Index N.k Q ⊕ Fin m) (c : Fin 2)
    (a : Label) (σ : SpinConfiguration 2) :
    let A := layout s b w Q x
    let U := table N b w W ν z n h Q x
    ((ordinaryPlan ν W N.k n L).tuned (A.template (i,c))).first (A.entry (i,c)) a σ =
      ∑ d, value (globalProbe (U.pos i) d) (Chain.probe a) * U.velocity i d c σ := by
  cases i with
  | inl i => exact s.ordinary_first hℓ (hp.1 i) c a σ
  | inr i =>
    exact first s.schedule.control.free s.lattice s.fraction s.span_large
      (x i) c a (margin s (hp.2 i) c) σ

theorem reads :
    Reads (layout s b w Q x) (ordinaryPlan ν W N.k n L) (table N b w W ν z n h Q x) := by
  let T := table N b w W ν z n h Q x
  have hw : WindowData T.pos T.signal T.velocity := by
    constructor
    · rintro ⟨i,c⟩
      change Continuous ((table N b w W ν z n h Q x).signal (i,c))
      rw [← assigned_signal s hℓ hp i c]
      exact Chain.Variation.Plan.continuous_signal _ _
    intro i a c
    cases i with
    | inl i =>
      have hc : Continuous (Response.Root.channel N b w W ν i (some a) c) :=
        Signal.continuous_field _ _ _
      exact hc.const_smul (Chain.cost h⁻¹ a)
    | inr i => exact (continuous_moving z (mesh n) h (x i) a c).const_smul (h ^ 4)
  refine ⟨hw, fun u => assigned_signal s hℓ hp u.1 u.2, ?_⟩
  intro u a
  funext σ
  rw [Chain.Flow.full, WindowData.drive_apply]
  exact assigned_first s hℓ hp u.1 u.2 a σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External
end
