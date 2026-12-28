module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Frame

/-! The label positions and the active lattice anchors stay fixed
as the height field varies. All displayed costs share this field. -/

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
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change

open Annulus (Budget)

structure Panel where
  N : Nets
  b : Bool
  w : Nets.Sample
  ν : Grid.Law
  W : Grid.Window
  z : Spacing → Spacing
  n : ℕ
  h : ℝ
  M : ℝ
  d : ℝ
  m : ℕ
  x : Fin m → Point 2
  E : ℝ

namespace Panel

variable (s : Panel)

abbrev Q := (s.d + 4) / s.h
abbrev Label := Index s.N s.Q s.m
abbrev base := table s.N s.b s.w s.W s.ν s.z s.n s.h s.Q s.x
abbrev fresh (η : Height.Label) := Nets.replaceHeight s.b s.w η
abbrev view (η : Height.Label) := table s.N s.b (s.fresh η) s.W s.ν s.z s.n s.h s.Q s.x

theorem pos (η : Height.Label) : (s.view η).pos = s.base.pos :=
  refresh_pos s.N s.b s.w s.W s.ν s.z s.n s.h s.Q s.x η

theorem anchor (η : Height.Label) (j : Site) :
    s.N.anchor (s.fresh η) (s.b,j) = s.N.anchor s.w (s.b,j) :=
  congrArg Mesh.Root.nearest (s.N.point_replaceHeight s.b s.w η _)

structure Valid (s : Panel) : Prop where
  free : IsFreeBoundaryState betaChi s.ν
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

variable {s}

theorem Valid.phaseIn (hs : s.Valid) (η : Height.Label) :
    Response.Root.phaseIn s.b (s.fresh η) := by
  have ht : ∀ b w, Response.Root.phaseIn b w →
      Response.Root.phaseIn b (Nets.replaceHeight b w η) := by
    intro b w
    cases b <;> exact id
  exact ht _ _ hs.phase

theorem Valid.depth (hs : s.Valid) : 1 ≤ s.M := by linarith only [hs.large]

theorem Valid.width (hs : s.Valid) : 0 < s.h * s.M :=
  mul_pos hs.fraction (zero_lt_one.trans_le hs.depth)

theorem Valid.size (hs : s.Valid) : s.h ≤ 1 :=
  (le_mul_of_one_le_right hs.fraction.le hs.depth).trans (hs.small.trans (by norm_num))

theorem Valid.room (hs : s.Valid) : 8 * s.h ≤ s.h * s.M :=
  (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.large]) hs.fraction.le)

theorem Valid.measurable (hs : s.Valid) (j : s.Label × Fin 2) :
    Measurable (s.base.signal j) :=
  ((extend_finite _ s.z (mesh s.n) s.h
    (Response.Root.ordinary_moment hs.free s.W s.N s.b s.w s.n s.h s.Q) s.x).signal j).measurable

variable {I J : Type} {j : s.Label} {e : I ↪ s.Label} {U : Height.Label → Grid.Table I}

def Crop (s : Panel) (j : s.Label) (e : I ↪ s.Label)
    (U : Height.Label → Grid.Table I) :=
  ∀ η, Trim {s.view η with root := j} (U η) e (100 * (s.h*s.M))

theorem Crop.center (ht : s.Crop j e U) (η : Height.Label) :
    (U η).pos (U η).root = s.base.pos j := by
  have he : j = e (U η).root := (ht η).root
  exact ((ht η).pos _).trans (by change (s.view η).pos _ = _; rw [s.pos, ← he])

theorem Crop.signal (ht : s.Crop j e U) (η : Height.Label) :
    (U η).signal = fun i => (s.view η).signal (e i.1,i.2) := by
  funext i
  exact (ht η).signal i.1 i.2

theorem Crop.pos (ht : s.Crop j e U) (η : Height.Label) :
    (U η).pos = s.base.pos ∘ e := by
  funext i
  exact ((ht η).pos i).trans (congrFun (s.pos η) (e i))

theorem Crop.includes (ht : s.Crop j e U) :
    Includes s.N s.b s.w e s.n (s.base.pos j) (100*(s.h*s.M)) := by
  intro i hi
  let η := (Nets.side s.w s.b).1.2
  apply (ht η).covers (.inl i)
  change Interaction.radius ((s.view η).pos (.inl i) - (s.view η).pos j) ≤ _
  rw [s.pos]
  exact hi

variable [Fintype I] [Fintype J]

theorem Valid.tv (hs : s.Valid) (hj : s.base.pos j ∈ carrier s.d) (ht : s.Crop j e U)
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

theorem Valid.localTV (hs : s.Valid) (hj : s.base.pos j ∈ carrier s.d) (ht : s.Crop j e U) :
    Budget (fun η => Rigid.localTV (s.view η) (U η) s.ν (mesh s.n) s.h (s.h*s.M)) s.E :=
  hs.tv hj ht hs.room (by linarith only [hs.width]) le_rfl s.view _ s.pos

theorem Valid.centerTV (hs : s.Valid) (hj : s.base.pos j ∈ carrier s.d) (ht : s.Crop j e U) :
    ∃ f, Budget f (2 * s.E) ∧
      ∀ η, Price.centerTV s.ν (U η) (mesh s.n) s.h (s.h*s.M) (f η) := by
  have hp := hs.width
  exact Annulus.Frame.both fun δ hδ =>
    hs.tv hj ht (Support.shell_room hs.fraction hs.large hδ)
      (by rcases hδ with rfl|rfl <;> linarith only [hp])
      (by rcases hδ with rfl|rfl <;> linarith only [hp]) U _ ht.pos

end Panel

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
