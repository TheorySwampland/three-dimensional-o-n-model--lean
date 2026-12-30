module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Quarter
import Mathlib.Tactic.Linarith

/-! The finite table with the relative readings restored is linear
in the state on the larger disk. All the hypotheses on the input
vectors are finiteness conditions on the actual observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table

open Filter MeasureTheory Real Set
open Loop (patch latitude Weight)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped Topology

variable {a b c h θ r κ : ℝ} {n k l : ℕ}

open Metric
open Corner.Shape (radius radius_pos radius_strict)
open Latitude (widths belt)
open Physical (core hull thickness)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T : ℝ} {z : ℝ × ℝ}

open Corner (Rotations Polar rotateSphere)
open Corner.Shape (reading_fixed)
open Latitude (tubeCost)
open Physical (arc)
open UniqueCFT.Entropy.Sweep.ArcLoop (overlap_union rotated)
local notation "R" => Corner.Mix.reading

open Corner.Mix (Together Admissible)
open Physical (north south first last)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_norm)

variable {x y u v : H} {A B : Set ℂ}

structure Domain (G : Ground H) (z : ℝ × ℝ) (n : ℕ) (x : H) : Prop where
  relative : Admissible (upper G z) x G.vacuum
  ring : Form.Measured (lower G z) (upper G z).commutant x
  quarter : Form.Measured (net G z (north (Loop.Ratio.radius z)))
    (net G z (south (Loop.Ratio.radius z))) x
  pole : x ≠ 0 → info (Read.Mix.direction x) (net G z)
    (Physical.outer (Loop.Ratio.radius z)) (Physical.inner (Loop.Ratio.radius z)) ≠ ⊤
  slot : ∀ k : ℕ, 0 < k → k+2 ≤ 12*n → x ≠ 0 → info (Read.Mix.direction x) (net G z)
    (Physical.first n k (Loop.Ratio.radius z)) (Physical.last n k (Loop.Ratio.radius z)) ≠ ⊤

theorem upper_eq (G : Ground H) (hz : z ∈ patch) :
    net G z (hull (Loop.Ratio.radius z)) = upper G z := by
  rw [net,placed,hull_eq hz,upper]

theorem arc_subset (a b κ : ℝ) : arc a b κ ⊆ hull κ := by
  intro w hw
  obtain ⟨s,_,hs⟩ := UniqueCFT.Entropy.Sweep.ArcLoop.mem.mp hw
  rw [hull,mem_ball,add_comm]
  exact (dist_triangle w _ 0).trans_lt (add_lt_add_of_lt_of_le hs
    ((dist_zero_right _).trans (orbit_norm one_pos s)).le)

theorem window_subset (w : Seamless (planeNet G.net)) (hz : z ∈ patch)
    (ha : A ⊆ hull (Loop.Ratio.radius z)) (hb : B ⊆ hull (Loop.Ratio.radius z)) :
    net G z (A ∪ B) ≤ upper G z := by
  rw [← upper_eq G hz]
  exact (w.placed (orbit_pos hz)).planar.isotone (union_subset ha hb)

theorem cyclic_annulus (w : Seamless (planeNet G.net)) (hs : Corner.Circles G)
    (hz : z ∈ patch) : Cyclic (truncateRail (upper G z) (lower G z)) G.vacuum := by
  obtain ⟨u,hu⟩ := annulus_nonempty hz
  have ho : IsOpen (annulus z) := isOpen_ball.sdiff isClosed_closedBall
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho u hu
  obtain ⟨hh,_⟩ := hs u r hr
  have hc : Cyclic (planeNet G.net (ball u r)) G.vacuum := hh.1
  exact hc.mono ((w.planar.isotone hi).trans (le_meet.mpr ⟨w.planar.isotone sdiff_subset,
    w.planar.locality (disjoint_left.mpr fun _ h h' => h.2 (ball_subset_closedBall h'))⟩))

variable [TopologicalSpace.SeparableSpace H]

theorem slot_sum (w : Seamless (planeNet G.net)) (hΩ : ‖G.vacuum‖ = 1)
    (hz : z ∈ patch) (hk : 0 < k) (ht : k+2 ≤ 12*n)
    (he : Together (upper G z) x y u v)
    (hx : Domain G z n x) (hy : Domain G z n y) (hu : Domain G z n u) (hv : Domain G z n v) :
    slotEnergy G x z n k + slotEnergy G y z n k =
      slotEnergy G u z n k + slotEnergy G v z n k := by
  let κ := Loop.Ratio.radius z
  have hl : net G z (Physical.first n k κ ∪ Physical.last n k κ) ≤ upper G z :=
    window_subset w hz (arc_subset ..) (arc_subset ..)
  have hh {a : H} (h : Domain G z n a) :
      Form.Finite (net G z) (Physical.first n k κ) (Physical.last n k κ) a G.vacuum :=
    ⟨h.relative.mono hΩ hl,h.slot k hk ht⟩
  exact Form.corner_sum (w.placed (orbit_pos hz)) (crossed (ratio_mem hz) ..) hΩ
    (he.mono hl) (hh hx) (hh hy) (hh hu) (hh hv)

theorem pole_sum (w : Seamless (planeNet G.net)) (hs : Corner.Circles G)
    (hΩ : Vacuum G.vacuum) (hz : z ∈ patch)
    (he : Together (upper G z) x y u v)
    (hx : Domain G z n x) (hy : Domain G z n y) (hu : Domain G z n u) (hv : Domain G z n v) :
    poleEnergy G x z + poleEnergy G y z = poleEnergy G u z + poleEnergy G v z := by
  let κ := Loop.Ratio.radius z
  have hκ := ratio_mem hz
  have hw : Seamless (net G z) := w.placed (orbit_pos hz)
  have hf : join (net G z (north κ)) (net G z (south κ)) ≤ upper G z :=
    (quarter_join w hz).le.trans (window_subset w hz (arc_subset ..) (arc_subset ..))
  have hq {a : H} (h : Domain G z n a) :
      Form.Pair (net G z (north κ)) (net G z (south κ)) a G.vacuum :=
    ⟨h.relative.mono hΩ.unit hf,h.quarter⟩
  have ht : Crossed (north κ) (south κ) := crossed hκ _ _ _ _
  have h₁ := Form.pair_sum (hw.planar.matrix _ ht.first ht.first_bounded)
    (hw.planar.matrix _ ht.last ht.last_bounded)
    (hw.planar.locality ((Physical.quarter_disjoint hκ).mono subset_closure subset_closure))
    (he.mono hf) hΩ.unit (hq hx) (hq hy) (hq hu) (hq hv)
  have hr {a : H} (h : Domain G z n a) :
      Form.InteriorDomain (lower G z) (upper G z) a G.vacuum := ⟨h.relative,h.ring⟩
  obtain ⟨hc,_⟩ := hs 0 _ ((radii hz).1.trans (radii hz).2)
  have h₂ := Form.exterior_sum (w.planar.matrix _ isOpen_ball isBounded_ball)
    (w.planar.matrix _ isOpen_ball isBounded_ball)
    (w.planar.isotone (ball_subset_ball (radii hz).2.le)) hc.2 (cyclic_annulus w hs hz)
    he hΩ (hr hx) (hr hy) (hr hu) (hr hv)
  have hp : net G z (Physical.outer κ ∪ Physical.inner κ) ≤ upper G z :=
    (annulus_eq G hz).le.trans (w.planar.isotone sdiff_subset)
  have hl {a : H} (h : Domain G z n a) :
      Form.Finite (net G z) (Physical.outer κ) (Physical.inner κ) a G.vacuum :=
    ⟨h.relative.mono hΩ.unit hp,h.pole⟩
  have h₃ := Form.corner_sum hw (pole_crossed hκ) hΩ.unit
    (he.mono hp) (hl hx) (hl hy) (hl hu) (hl hv)
  have hm := congrArg (fun a => a * (mutualInfo G.vacuum (net G z (north κ)) (net G z (south κ)) +
    Physical.ring G.vacuum (net G z) κ)) (Form.mass he)
  dsimp only [poleEnergy,lower,upper,κ] at h₁ h₂ h₃ hm ⊢
  linarith only [h₁,h₂,h₃,hm]

theorem table_sum (w : Seamless (planeNet G.net)) (hs : Corner.Circles G)
    (hΩ : Vacuum G.vacuum) (hz : z ∈ patch) (he : Together (upper G z) x y u v)
    (hx : Domain G z n x) (hy : Domain G z n y) (hu : Domain G z n u) (hv : Domain G z n v) :
    table G x z n + table G y z n = table G u z n + table G v z n := by
  have hh : Quiet.reading (poleEnergy G x z - poleEnergy G v z)
      (fun k => slotEnergy G x z n k - slotEnergy G v z n k) n =
      Quiet.reading (poleEnergy G u z - poleEnergy G y z)
        (fun k => slotEnergy G u z n k - slotEnergy G y z n k) n := by
    apply congr
    · linarith only [pole_sum w hs hΩ hz he hx hy hu hv]
    intro k hk ht
    linarith only [slot_sum w hΩ.unit hz hk ht he hx hy hu hv]
  rw [linear,linear] at hh
  unfold table
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table
