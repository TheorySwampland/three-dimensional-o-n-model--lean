module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Fitted

/-! Fix all design parameters except the height field. The same captured volume covers the large table, every local stress table and every marked crop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



/-- A single marked experiment at a fixed pair of external positions. -/
structure Frame where
  N : Nets
  b : Bool
  w : Nets.Sample
  W : Grid.Window
  ν : Grid.Law
  z : Spacing → Spacing
  u : Test
  R : Local.Region u
  n : ℕ
  h : ℝ
  A : ℝ
  c : ℝ
  d : ℝ
  x : Point 2
  y : Point 2
  E : ℝ

namespace Frame

variable (s : Frame)

abbrev M := depth s.A s.h
abbrev L := (s.d+4)/s.h
abbrev Label := Index s.N s.L
abbrev table := Root.markedTable s.N s.b s.w s.W s.ν s.z s.n s.h s.L s.c s.x s.y
abbrev refresh (η : Height.Label) := Nets.replaceHeight s.b s.w η
abbrev view (η : Height.Label) :=
  Root.markedTable s.N s.b (s.refresh η) s.W s.ν s.z s.n s.h s.L s.c s.x s.y

structure Valid : Prop where
  free : IsFreeBoundaryState betaChi s.ν
  ready : Root.Ready s.R s.n s.A s.h
  large : 524288 ≤ s.M
  length : s.N.length s.b = s.n*s.h
  comparable : s.N.Comparable
  phase : Root.phaseIn s.b s.w
  left : s.x ∈ tsupport ⇑s.u.left
  right : s.y ∈ tsupport ⇑s.u.right
  positive : 0 < s.d
  carrier : ∀ p ∈ s.R.carrier, ‖p‖ ≤ s.d
  active : ∀ p ∈ Support.active s.u, ‖p‖ ≤ s.d
  nonneg : 0 ≤ s.E
  estimate : Estimate s.N s.b s.ν s.W s.M s.E

theorem pos (η : Height.Label) : (s.view η).pos = s.table.pos :=
  U_marked_pos s.N s.b s.w s.W s.ν s.z s.n s.h s.L s.c s.x s.y η

theorem anchor (η : Height.Label) (i : Site) :
    s.N.anchor (s.refresh η) (s.b,i) = s.N.anchor s.w (s.b,i) :=
  congrArg Mesh.Root.nearest (s.N.point_replaceHeight s.b s.w η (s.b,i))

variable {s}

theorem Valid.fresh (hs : s.Valid) (η : Height.Label) :
    Root.phaseIn s.b (s.refresh η) := by
  have hh : ∀ b w, Root.phaseIn b w → Root.phaseIn b (Nets.replaceHeight b w η) := by
    intro b w
    cases b <;> exact id
  exact hh _ _ hs.phase

theorem Valid.small (hs : s.Valid) : s.h ≤ 1 :=
  (le_mul_of_one_le_right hs.ready.spacing.le hs.ready.depth).trans hs.ready.width

theorem Valid.room (hs : s.Valid) : 8*s.h ≤ s.h*s.M := by
  have hm : 8 ≤ s.M := by linarith [hs.large]
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hm hs.ready.spacing.le)

theorem Valid.measurable (hs : s.Valid) (j : s.Label × Fin 2) :
    Measurable (s.table.signal j) :=
  (((Root.ordinary_moment hs.free s.W s.N s.b s.w s.n s.h s.L).extend
    s.z (mesh s.n) s.h s.c s.x s.y).signal j).measurable

theorem Valid.inside (hs : s.Valid) : Support.Inside s.table (mesh s.n) s.h :=
  (Support.ordinary s.ν s.W hs.ready.positive hs.ready.spacing hs.length s.w s.L).extend
    s.z hs.ready.spacing hs.ready.toScale.mesh_le s.c s.x s.y

theorem Valid.anchor_bound (hs : s.Valid) (j : Grid.Net.Index s.N.k s.L)
    (hj : s.N.anchor s.w (s.b,j.val) ∈ s.R.roots (mesh s.n)) :
    ‖s.table.pos (.inl j)‖ ≤ s.d + 2 := by
  let r := s.N.anchor s.w (s.b,j.val)
  have hr : j.val ∈ s.N.single s.w r s.b := (s.N.wide_frame s.w.1 s.b).mem_labels.mpr rfl
  have hp := hs.carrier _ ((s.R.mem_roots _ _).mp hj)
  refine (norm_le_norm_sub_add _ (position (mesh s.n) r)).trans ?_
  exact (add_le_add (Root.anchor_error hr s.n) hp).trans (by
    linarith [hs.ready.toScale.mesh_le, hs.small])

variable {I J : Type} [Fintype I] [Fintype J] {v : ℝ} {p : Point 2}

theorem Valid.endpoint (hs : s.Valid) (hp : ‖p‖ ≤ s.d+2)
    (hv : 8*s.h ≤ v) (hu : s.h*s.M/65536 ≤ v) (hv' : v ≤ s.h*s.M)
    {e : I ↪ s.Label}
    (he : ∀ j : Grid.Net.Index s.N.k s.L,
      radius (s.table.pos (.inl j) - p) ≤ 100*(s.h*s.M) → Sum.inl j ∈ Set.range e)
    (V : Height.Label → Grid.Table J) (t : J → Point 2)
    (ht : ∀ η, (V η).pos = t) :
    Budget (fun η => Height.Endpoint.tv s.ν
      (fun j : I × Fin 2 => (s.view η).signal (e j.1,j.2))
      (Support.inner (mesh s.n) p v) (Support.exterior (V η) (mesh s.n) s.h p v)) s.E := by
  let η₀ := (Nets.side s.w s.b).1.2
  have hc := core_of_range (e := e) hs.ready.positive hs.ready.spacing hs.small
    hs.length hs.phase hs.positive.le hp hs.ready.width hv hv' he
  have hb := Estimate.endpoint hs.estimate hs.comparable hs.ready.positive hs.length s.z s.c s.x s.y
    hs.measurable hs.inside hv hu hv' hc (V η₀)
  simp only [Support.exterior, ht] at hb ⊢
  exact hb

end Frame

namespace Frame

variable {s : Frame} {I : Type} {j : s.Label} {e : I ↪ s.Label}
    {V : Height.Label → Grid.Table I}

def Crop (s : Frame) (j : s.Label) (e : I ↪ s.Label)
    (V : Height.Label → Grid.Table I) : Prop :=
  ∀ η, Mesh.Root.Trim {s.view η with root := j} (V η) e (100*(s.h*s.M))

theorem Crop.center (ht : s.Crop j e V) (η : Height.Label) :
    (V η).pos (V η).root = s.table.pos j := by
  have he : j = e (V η).root := (ht η).root
  exact ((ht η).pos _).trans (by change (s.view η).pos _ = _; rw [s.pos, ← he])

theorem Crop.signal (ht : s.Crop j e V) (η : Height.Label) :
    (V η).signal = fun i => (s.view η).signal (e i.1,i.2) := by
  funext i
  exact (ht η).signal i.1 i.2

theorem Crop.pos (ht : s.Crop j e V) (η : Height.Label) :
    (V η).pos = s.table.pos ∘ e := by
  funext i
  exact ((ht η).pos i).trans (congrFun (s.pos η) (e i))

theorem Crop.range (ht : s.Crop j e V) (i : Grid.Net.Index s.N.k s.L)
    (hi : radius (s.table.pos (.inl i) - s.table.pos j) ≤ 100 * (s.h*s.M)) :
    Sum.inl i ∈ Set.range e := by
  let η := (Nets.side s.w s.b).1.2
  have hx : Critical.Interaction.radius ((s.view η).pos (.inl i) - (s.view η).pos j)
      ≤ 100 * (s.h*s.M) := by
    rw [Geometry.interaction_radius, s.pos]
    exact hi
  exact (ht η).covers (.inl i) hx

variable [Fintype I]

theorem Valid.localTV (hs : s.Valid) (hj : ‖s.table.pos j‖ ≤ s.d+2) (ht : s.Crop j e V) :
    Budget (fun η => Price.localTV (s.view η) (V η) s.ν (mesh s.n) s.h (s.h*s.M)) s.E := by
  have hp : 0 < s.h*s.M := mul_pos hs.ready.spacing (zero_lt_one.trans_le hs.ready.depth)
  have hb := hs.endpoint hj hs.room (by linarith) le_rfl ht.range
    s.view s.table.pos s.pos
  simp only [Price.localTV, ht.signal, ht.center]
  exact hb

theorem Valid.shell (hs : s.Valid) (hj : ‖s.table.pos j‖ ≤ s.d+2)
    (ht : s.Crop j e V) (δ : ℝ) (hδ : Nets.shellScale δ) :
    Budget (fun η => Height.Endpoint.tv s.ν (V η).signal
      (Support.inner (mesh s.n) ((V η).pos (V η).root) (δ * (s.h*s.M)))
      (Support.exterior (V η) (mesh s.n) s.h ((V η).pos (V η).root) (δ * (s.h*s.M)))) s.E := by
  have hp : 0 < s.h*s.M := mul_pos hs.ready.spacing (zero_lt_one.trans_le hs.ready.depth)
  have hb := hs.endpoint hj (Support.shell_room hs.ready.spacing hs.large hδ)
    (by rcases hδ with rfl|rfl <;> linarith) (by rcases hδ with rfl|rfl <;> linarith)
    ht.range V _ ht.pos
  simp only [ht.signal, ht.center]
  exact hb

theorem both {F : ℝ → Height.Label → ℝ} {E : ℝ}
    (hf : ∀ δ, Nets.shellScale δ → Budget (F δ) E) :
    ∃ f, Budget f (2*E) ∧ ∀ η δ, Nets.shellScale δ → F δ η ≤ f η := by
  have h₁ := hf (1/512) (Or.inl rfl)
  have h₂ := hf (1/65536) (Or.inr rfl)
  refine ⟨_, (h₁.add h₂).mono (two_mul _).symm.le, ?_⟩
  rintro η δ (rfl|rfl)
  · exact le_add_of_nonneg_right (h₂.nonneg η)
  · exact le_add_of_nonneg_left (h₁.nonneg η)

theorem Valid.centerTV (hs : s.Valid) (hj : ‖s.table.pos j‖ ≤ s.d+2)
    (ht : s.Crop j e V) :
    ∃ f, Budget f (2*s.E) ∧
      ∀ η, Price.centerTV s.ν (V η) (mesh s.n) s.h (s.h*s.M) (f η) :=
  both (hs.shell hj ht)

end Frame


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
