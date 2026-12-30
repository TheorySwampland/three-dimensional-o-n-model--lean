module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Frame
public import UniqueCFT.Entropy.Isolated.Test
public import UniqueCFT.Entropy.Pulse.NotchSeam
import UniqueCFT.Conformal.WordVacuum

/-! A half-annulus used as the condition in a circular frame.
At an exact cut its complementary condition can be substituted at
no cost. The new condition is the whole lower half of the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

private theorem complement (q : Lower.Source G τ V) (hr : 0 < r) (ht : 0 < t) (c : ℂ) :
    let P := planeNet G.net
    P (closure (region c r t))ᶜ ≤
      join (join (P (below c.im ∩ ball c r)) (P (ball c r)).commutant) (P (probe c t)) := by
  let W := (closure (region c r t))ᶜ
  let D := below c.im ∩ ball c r
  let L := (closedBall c r)ᶜ
  let Y := probe c t
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  have hseam := (Cell.circle w c hr).union (Cell.circle w c ht)
  have hd : IsOpen D := (below_open _).inter isOpen_ball
  have hl : IsOpen L := isClosed_closedBall.isOpen_compl
  have hy : IsOpen Y := probe_open _ _
  have hw : IsOpen W := isClosed_closure.isOpen_compl
  have he : planeNet G.net L ≤ (planeNet G.net (ball c r)).commutant :=
    q.planar.locality (disjoint_compl_left.mono_right ball_subset_closedBall)
  dsimp only
  rw [hseam.unbounded w hw]
  refine (q.horizontal.join (t := c.im) (hw.sdiff hseam.closed) hd (hl.union hy) ?_).trans
    (join_le.mpr ⟨(le_join_left ..).trans (le_join_left ..),
      (Table.two_open w hl hy).trans (join_mono (he.trans (le_join_right ..)) le_rfl)⟩)
  intro z hz hne
  have hn : z ∉ sphere c r := fun h => hz.2 (.inl h)
  have hn' : z ∉ sphere c t := fun h => hz.2 (.inr h)
  rcases lt_or_gt_of_ne (mt mem_sphere.mpr hn) with hi|hi
  · rcases hne.lt_or_gt with h|h
    · exact .inl ⟨h,mem_ball.mpr hi⟩
    rcases lt_or_gt_of_ne (mt mem_sphere.mpr hn') with hu|hu
    · exact .inr (.inr ⟨h,mem_ball.mpr hu⟩)
    exact (hz.1 (subset_closure ⟨⟨h,fun hh => hu.not_ge (mem_closedBall.mp hh)⟩,
      mem_ball.mpr hi⟩)).elim
  exact .inr (.inl (fun h => hi.not_ge (mem_closedBall.mp h)))

variable [TopologicalSpace.SeparableSpace H]

theorem reverse (q : Lower.Source G τ V) (hg : Corner.Circles G)
    (hr : 0 < r) (ht : 0 < t) (hs : t ≤ r)
    (he : (planeNet G.net (closure (region c r t))ᶜ).commutant = planeNet G.net (region c r t)) :
    frameCharge G.vacuum (planeNet G.net) (base c t) (ball c r) (probe c t) ≤
      frameCharge G.vacuum (planeNet G.net) (below c.im) (ball c r) (probe c t) := by
  let P := planeNet G.net
  let D := P (below c.im ∩ ball c r)
  let X := P (region c r t)
  let Y := P (probe c t)
  let B := (P (ball c r)).commutant
  have hc (E : Set ℂ) (ho : IsOpen E) (hn : E.Nonempty) : Cyclic (P E) G.vacuum := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨s,h,h'⟩ := isOpen_iff.mp ho u hu
    obtain ⟨hv,_⟩ := hg u s h
    have h₁ : Cyclic (P (ball u s)) G.vacuum := hv.1
    exact h₁.mono (q.planar.isotone h')
  have hy : (spatialGain G.vacuum).test Y :=
    q.planar.spatial_test (q.circles 1 one_pos) hc (probe_open _ _)
      (isBounded_ball.subset inter_subset_right)
  have h₁ : Apart D Y := q.planar.locality (disjoint_left.mpr fun _ h h' =>
    (show _ < c.im from h.1).not_ge (show c.im < _ from h'.1).le)
  have h₂ : Apart B Y := anti (q.planar.isotone (inter_subset_right.trans (ball_subset_ball hs)))
  have h₃ : Apart X Y := q.planar.locality (disjoint_left.mpr fun _ h h' =>
    h.1.2 (ball_subset_closedBall h'.2))
  have h₄ : Apart X D := q.planar.locality (disjoint_left.mpr fun _ h h' =>
    (show c.im < _ from h.1.1).not_ge (show _ < c.im from h'.1).le)
  have h₅ : Apart B D := anti (q.planar.isotone inter_subset_right)
  have hl : UniqueCFT.Entropy.PulseWord.Algebra.cap (join D B) Y ≤ X :=
    (anti (complement q hr ht c)).trans_eq he
  have hu : join X B ≤ UniqueCFT.Entropy.PulseWord.Algebra.cap D Y :=
    (h₄.join_left h₅).join_right (h₃.join_left h₂)
  exact (chargeAt_le_of_interval q.unit hl hu h₃ (cap_apart _ _)).trans
    ((UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit).dual (le_join_left D B)
      (h₁.join_left h₂) hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
