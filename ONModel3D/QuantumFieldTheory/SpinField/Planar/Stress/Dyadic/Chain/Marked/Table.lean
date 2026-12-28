module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Weighted

/-!
# Marked nets and their projected reports

A short table may retain either or both probes. The error is tested
against the original product before either probe noise is integrated.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Marked

open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology

section Projection

open Variation Posterior
open Root (Trim)

variable {I J : Type} {S : Layout I} {P : Plan} {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {D R N : ℝ} {L : ℕ}

def restrict (S : Layout I) (e : J ↪ I) : Layout J where
  entry u := S.entry (e u.1,u.2)
  length u := S.length (e u.1,u.2)
  template u := S.template (e u.1,u.2)

theorem Prepared.restrict {j : ℕ} (h : Prepared S P R N L j) (e : J ↪ I) :
    Prepared (Marked.restrict S e) P R N L j :=
  ⟨h.base, fun u => h.room (e u.1,u.2), fun u => h.fits (e u.1,u.2)⟩

theorem Reads.trim_data (h : Reads S P T) (he : Trim T U e D) :
    WindowData U.pos U.signal U.velocity where
  signal u := by
    obtain ⟨i,c⟩ := u
    rw [he.signal]
    exact h.data.signal _
  rate i b c := by
    rw [he.velocity]
    exact h.data.rate _ _ _

theorem Reads.trim (h : Reads S P T) (he : Trim T U e D) :
    Reads (Marked.restrict S e) P U where
  data := h.trim_data he
  signal u := (h.signal (e u.1,u.2)).trans (he.signal _ _).symm
  first u a := by
    refine (h.first (e u.1,u.2) a).trans ?_
    funext σ
    simp only [Flow.full, WindowData.drive_apply, he.pos, he.velocity]

theorem Reads.reroot (h : Reads S P T) (i : I) : Reads S P {T with root := i} :=
  ⟨h.data, h.signal, h.first⟩

theorem Reads.mild (h : Reads S P T) (hs : Prepared S P R N L 0) :
    (∀ u, Mild P.law L (T.signal u)) ∧
    (∀ i a c, Mild P.law L ⇑(h.data.drive i (probe a) c)) ∧
    (∀ i a b c, Mild P.law L ⇑(h.acceleration.change i a b c)) := by
  refine ⟨fun u => ?_, fun i a c => ?_, fun i a b c => ?_⟩
  · rw [← h.signal]
    exact (hs.room u).signal_mild (hs.fits u) (by decide)
  · change Mild P.law L (Flow.full h.data a (i,c))
    rw [← h.first]
    exact (hs.room (i,c)).first_mild (hs.fits (i,c)) (by decide) a
  exact (hs.room (i,c)).second_mild (hs.fits (i,c)) (by decide) a b

variable [Fintype I] [Fintype J]

theorem Reads.central (h : Reads S P T) (hs : Prepared S P R N L 0)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    Central h.acceleration P.law L :=
  h.realizes.central (hs.admissible rfl hm)

open Response.Probe (Weighted motionRowPrice Bounds MotionAt)

variable {A : Layout (I ⊕ Fin 2)} {B : Grid.Table (I ⊕ Fin 2)}
    {f : J ↪ I ⊕ Fin 2} {h a C : ℝ}

theorem Reads.weighted (hr : Reads A P B) (hp : Prepared A P R N L 0)
    (ht : Bounds P.law h a C B) {i : I ⊕ Fin 2} (he : Trim {B with root := i} U f D) (ha : 0 < a) (hc : 1 ≤ C)
    (hL : 32 ≤ a * L) (hC : C ≤ L)
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ L) (hv : MotionAt L) (m : ℝ) :
    Weighted P.law B U f m (motionRowPrice (I ⊕ Fin 2) L a C m) := by
  have hr' := (hr.reroot i).trim he
  have hp' := hp.restrict f
  obtain ⟨h₁, h₂, h₃⟩ := hr'.mild hp'
  exact ht.weighted he ha hc hp.base.schedule.size hL hC hm hv
    (hr'.central hp' hm) h₁ h₂ h₃ m

end Projection

open Variation Root
open Critical.Interaction hiding radius

variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {n L : ℕ}
    {h D : ℝ} {N : Nets} {b : Bool} {w : Nets.Sample} {x y : Point 2} {Q : ℝ}

def table (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window) (ν : Grid.Law)
    (z : Spacing → Spacing) (n : ℕ) (h Q : ℝ) (x y : Point 2) :=
  Response.Root.markedTable N b w W ν z n h Q (h ^ 4) x y

namespace Setting

variable (s : Setting ν W z N.k n h D L)

def layout (b : Bool) (w : Nets.Sample) (Q : ℝ) (x y : Point 2) :
    Layout (Grid.Net.Index N.k Q ⊕ Fin 2) where
  entry u := Sum.elim (fun i : Grid.Net.Index N.k Q => localChannel N b w n i.val u.2)
    (fun i => external ν z n h (![x,y] i) u.2) u.1
  template u := Sum.elim (fun _ => none) (fun _ => some (radial,4)) u.1
  length u := by
    rcases u with ⟨i|i, c⟩
    · exact N.length_pos b
    exact span_pos s.lattice s.fraction

include s

theorem prepared (hℓ : N.length b = n * h) (hp : Positioned N b w n L Q x y) :
    Prepared (s.layout b w Q x y) (ordinaryPlan ν W N.k n L) (n*h) D L 0 where
  base := s.ordinary_room
  room u := by
    rcases u with ⟨i|i,c⟩
    · exact s.ordinary_room
    exact s.probe_room
  fits u := by
    rcases u with ⟨i|i,c⟩
    · exact s.local_fits hℓ (hp.1 i) c
    exact s.external_fits (hp.2 i) c

private theorem margin (hp : Positioned N b w n L Q x y) (i : Fin 2) :
    ‖(n : ℝ) • (![x,y] i)‖ + span n h / 2 < cutoff n L := by
  have he := s.probe_room.fits_box (s.external_fits (hp.2 i) 0) (by decide)
  simp only [Plan.center, probePlan, external, zero_add] at he
  exact he

private theorem assigned_signal (hℓ : N.length b = n * h)
    (hp : Positioned N b w n L Q x y) (i : Grid.Net.Index N.k Q ⊕ Fin 2) (c : Fin 2) :
    let A := s.layout b w Q x y
    ((ordinaryPlan ν W N.k n L).tuned (A.template (i,c))).signal (A.entry (i,c)) =
      (table N b w W ν z n h Q x y).signal (i,c) := by
  cases i with
  | inl i => exact s.ordinary_signal hℓ (hp.1 i) c
  | inr i =>
    exact signal_initial s.schedule.control.free s.lattice s.fraction s.span_large
      (![x,y] i) c (s.margin hp i).le

set_option maxHeartbeats 800000 in
private theorem assigned_first (hℓ : N.length b = n * h)
    (hp : Positioned N b w n L Q x y) (i : Grid.Net.Index N.k Q ⊕ Fin 2) (c : Fin 2)
    (a : Label) (σ : SpinConfiguration 2) :
    let A := s.layout b w Q x y
    let T := table N b w W ν z n h Q x y
    ((ordinaryPlan ν W N.k n L).tuned (A.template (i,c))).first (A.entry (i,c)) a σ =
      ∑ d, value (globalProbe (T.pos i) d) (probe a) * T.velocity i d c σ := by
  cases i with
  | inl i => exact s.ordinary_first hℓ (hp.1 i) c a σ
  | inr i =>
    exact first_initial s.schedule.control.free s.lattice s.fraction s.span_large
      (![x,y] i) c a (s.margin hp i) σ

theorem reads (hℓ : N.length b = n * h) (hp : Positioned N b w n L Q x y) :
    Reads (s.layout b w Q x y) (ordinaryPlan ν W N.k n L) (table N b w W ν z n h Q x y) := by
  let T := table N b w W ν z n h Q x y
  have hw : WindowData T.pos T.signal T.velocity := by
    constructor
    · rintro ⟨i,c⟩
      have he := s.assigned_signal hℓ hp i c
      change Continuous ((table N b w W ν z n h Q x y).signal (i,c))
      rw [← he]
      exact Plan.continuous_signal _ _
    intro i a c
    cases i with
    | inl i =>
      have hc : Continuous (Response.Root.channel N b w W ν i (some a) c) :=
        Signal.continuous_field _ _ _
      exact hc.const_smul (cost h⁻¹ a)
    | inr i =>
      change Continuous (if c = 0 then h ^ 4 • Response.Probe.moving z (mesh n) h (![x,y] i) a
        else (0 : Observable))
      split
      · exact (Response.Probe.continuous_moving _ _ _ _ _).const_smul _
      exact continuous_const
  refine ⟨hw, fun u => s.assigned_signal hℓ hp u.1 u.2, ?_⟩
  intro u a
  funext σ
  rw [Flow.full, WindowData.drive_apply]
  exact s.assigned_first hℓ hp u.1 u.2 a σ

variable {I : Type} [Fintype I] {U : Grid.Table I}
    {e : I ↪ Grid.Net.Index N.k Q ⊕ Fin 2} {i : Grid.Net.Index N.k Q ⊕ Fin 2} {a B R : ℝ}

theorem weighted (hℓ : N.length b = n * h) (hp : Positioned N b w n L Q x y)
    (ht : Response.Probe.Bounds ν h a B (Response.Root.markedTable N b w W ν z n h Q (h^4) x y))
    (he : Root.Trim {Response.Root.markedTable N b w W ν z n h Q (h^4) x y with root := i} U e R)
    (ha : 0 < a) (hb : 1 ≤ B) (hr : 32 ≤ a * L) (hB : B ≤ L)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) (hv : Response.Probe.MotionAt L) (m : ℝ) :
    Response.Probe.Weighted ν (Response.Root.markedTable N b w W ν z n h Q (h^4) x y)
      U e m (Response.Probe.motionRowPrice (Grid.Net.Index N.k Q ⊕ Fin 2) L a B m) :=
  (s.reads hℓ hp).weighted (s.prepared hℓ hp) ht he ha hb hr hB hm hv m

end Setting

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
