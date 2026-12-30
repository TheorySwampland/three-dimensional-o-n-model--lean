module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Bound

/-! Control the local and central comparisons for a thermal panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)
open Response
open Selection.Observation.Estimate.Discrete.Change
open Response.Annulus (Budget)
open Equator.Trace.Source.Local.Report.External.Shell (Panel endpoint)
open Equator.Trace.Source.Local.Report.External (carrier extend_finite)

variable {τ : ℝ}
variable {s : Panel}

structure Valid (τ : ℝ) (s : Panel) : Prop where
  free : Detect.Row τ s.ν
  lattice : 0 < s.n
  fraction : 0 < s.h
  length : s.N.length s.b = s.n * s.h
  large : 524288 ≤ s.M
  small : s.h * s.M ≤ 1 / 4
  phase : Response.Root.phaseIn s.b s.w
  comparable : s.N.Comparable
  positive : 0 < s.d
  points : ∀ i, ‖s.x i‖ ≤ s.d
  nonneg : 0 ≤ s.E
  estimated : Rigid.More.Estimated s.m s.N s.b s.ν s.W s.M s.E

theorem Valid.phaseIn (hs : Valid τ s) (η : Height.Label) :
    Response.Root.phaseIn s.b (s.fresh η) := by
  have ht : ∀ b w, Response.Root.phaseIn b w →
      Response.Root.phaseIn b (Nets.replaceHeight b w η) := by
    intro b w
    cases b <;> exact id
  exact ht _ _ hs.phase

theorem Valid.depth (hs : Valid τ s) : 1 ≤ s.M := by linarith only [hs.large]

theorem Valid.width (hs : Valid τ s) : 0 < s.h * s.M :=
  mul_pos hs.fraction (zero_lt_one.trans_le hs.depth)

theorem Valid.size (hs : Valid τ s) : s.h ≤ 1 :=
  (le_mul_of_one_le_right hs.fraction.le hs.depth).trans (hs.small.trans (by norm_num))

theorem Valid.room (hs : Valid τ s) : 8 * s.h ≤ s.h * s.M :=
  (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.large]) hs.fraction.le)

theorem Valid.measurable (hs : Valid τ s) (j : s.Label × Fin 2) :
    Measurable (s.base.signal j) :=
  ((extend_finite _ s.z (mesh s.n) s.h
    (ordinary_moment hs.free s.W s.N s.b s.w s.n s.h s.Q) s.x).signal j).measurable

variable {I J : Type} {j : s.Label} {e : I ↪ s.Label} {U : Height.Label → Grid.Table I}

variable [Fintype I] [Fintype J]

theorem Valid.tv (hs : Valid τ s) (hj : s.base.pos j ∈ carrier s.d) (ht : s.Crop j e U)
    {v : ℝ} (hv : 8*s.h ≤ v) (hu : s.h*s.M/65536 ≤ v) (hv' : v ≤ s.h*s.M)
    (T : Height.Label → Grid.Table J) (t : J → Point 2) (hT : ∀ η, (T η).pos = t) :
    Budget (fun η => Height.Endpoint.tv s.ν (U η).signal
      (Support.inner (mesh s.n) ((U η).pos (U η).root) v)
      (Support.exterior (T η) (mesh s.n) s.h ((U η).pos (U η).root) v)) s.E := by
  let η₀ := (Nets.side s.w s.b).1.2
  have hb := endpoint hs.estimated hs.lattice hs.fraction hs.size hs.length hs.phase
    hs.positive.le (p := s.base.pos j) hj (hs.small.trans (by norm_num)) hv hu hv'
    ht.includes hs.comparable s.z s.x hs.measurable (T η₀)
  simp only [Support.exterior, ht.signal, ht.center, hT] at hb ⊢
  exact hb

theorem Valid.localTV (hs : Valid τ s) (hj : s.base.pos j ∈ carrier s.d) (ht : s.Crop j e U) :
    Budget (fun η => Rigid.localTV (s.view η) (U η) s.ν (mesh s.n) s.h (s.h*s.M)) s.E :=
  hs.tv hj ht hs.room (by linarith only [hs.width]) le_rfl s.view _ s.pos

theorem Valid.centerTV (hs : Valid τ s) (hj : s.base.pos j ∈ carrier s.d) (ht : s.Crop j e U) :
    ∃ f, Budget f (2 * s.E) ∧
      ∀ η, Price.centerTV s.ν (U η) (mesh s.n) s.h (s.h*s.M) (f η) := by
  have hp := hs.width
  exact Annulus.Frame.both fun δ hδ =>
    hs.tv hj ht (Support.shell_room hs.fraction hs.large hδ)
      (by rcases hδ with rfl|rfl <;> linarith only [hp])
      (by rcases hδ with rfl|rfl <;> linarith only [hp]) U _ ht.pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell
end
