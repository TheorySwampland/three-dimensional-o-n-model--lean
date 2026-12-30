module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Slot
import UniqueCFT.Entropy.Loop.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Exterior
import Mathlib.Tactic.Ring

/-! Cancellation at the pole. The relative entropy on the two
quarters cancels the intersection of the long arcs, and the relative
entropy on their union cancels the interior correction to the
exterior mutual information. -/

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

open Physical (poleValue increment north south)
open UniqueCFT.Entropy.Sweep (PlanarMap)

open Physical (north south inner outer)
open UniqueCFT.Entropy.Sweep.ArcLoop (long₁ long₂ path₀ path₂)

theorem quarters (hκ : κ ∈ Ioo (1:ℝ) 2) :
    outer κ ∩ inner κ = Price.Pole.frame ⁻¹' (north κ ∪ south κ) := by
  have he : long₁ 1 (thickness κ) ∩ long₂ 1 (thickness κ) = north κ ∪ south κ := by
    rw [(Physical.gap_one hκ).overlap]
    unfold north south arc UniqueCFT.Entropy.Sweep.ArcLoop.region
    rw [path₀ one_pos,path₂ one_pos]
  rw [outer,Physical.inner,← preimage_inter,inter_comm,he]

theorem ring_union (hκ : κ ∈ Ioo (1:ℝ) 2) :
    outer κ ∪ inner κ =
      ball (0:ℂ) (1+thickness κ) \ closedBall 0 (1-thickness κ) := by
  rw [outer,Physical.inner,← preimage_union,union_comm,(Physical.gap_one hκ).cover]
  ext w
  simp only [mem_preimage,Set.mem_sdiff,mem_ball_zero_iff,mem_closedBall_zero_iff,
    Price.Pole.frame,LinearIsometryEquiv.norm_map]

theorem quarter_cost (hg : Rotations G ξ) (hz : z ∈ patch) (T : ℝ) :
    let κ := Loop.Ratio.radius z
    R (net G z (outer κ ∩ inner κ)) (ξ T) G.vacuum =
      R (net G z (north κ ∪ south κ)) (ξ T) G.vacuum := by
  dsimp only
  rw [quarters (ratio_mem hz)]
  have h := ratio_mem hz
  exact turn hg hz T (Circle.exp (-(π/4)))
    (((Physical.arc_nested 0 (4*angleWidth)).opened h).union
      ((Physical.arc_nested (8*angleWidth) (12*angleWidth)).opened h))
    ((((Physical.arc_nested 0 (4*angleWidth)).window h).bounded).union
      ((Physical.arc_nested (8*angleWidth) (12*angleWidth)).window h).bounded)

theorem quarter_pair (hg : Rotations G ξ) (hz : z ∈ patch) (T : ℝ) :
    let κ := Loop.Ratio.radius z
    let q := arcCost G (ξ T) z (4*angleWidth)
    R (net G z (north κ)) (ξ T) G.vacuum = q ∧
      R (net G z (south κ)) (ξ T) G.vacuum = q := by
  refine ⟨rfl,(cost hg hz T (8*angleWidth) (12*angleWidth)).trans ?_⟩
  rw [show 12*angleWidth-8*angleWidth = 4*angleWidth by ring]

theorem long_pair (hg : Rotations G ξ) (hz : z ∈ patch) (T : ℝ) :
    let κ := Loop.Ratio.radius z
    let q := arcCost G (ξ T) z (12*angleWidth)
    R (net G z (outer κ)) (ξ T) G.vacuum = q ∧
      R (net G z (inner κ)) (ξ T) G.vacuum = q := by
  have h := ratio_mem hz
  have ht (u v : ℝ) := turn hg hz T (Circle.exp (-(π/4)))
    ((Physical.arc_nested u v).opened h) ((Physical.arc_nested u v).window h).bounded
  refine ⟨(ht (8*angleWidth) (20*angleWidth)).trans ?_,ht 0 (12*angleWidth)⟩
  refine (cost hg hz T _ _).trans ?_
  rw [show 20*angleWidth-8*angleWidth = 12*angleWidth by ring]

theorem annulus_eq (G : Ground H) (hz : z ∈ patch) :
    let κ := Loop.Ratio.radius z
    net G z (outer κ ∪ inner κ) = planeNet G.net (annulus z) := by
  dsimp only
  rw [ring_union (ratio_mem hz),net,placed,placed_annulus hz]

theorem cap_pair (G : Ground H) (hx : ‖x‖ = 1) (z : ℝ × ℝ) :
    R (lower G z) x G.vacuum = Corner.disk G x (z.1-z.2) ∧
    R (upper G z) x G.vacuum = Corner.disk G x (z.1+z.2) := by
  rw [Corner.Mix.reading_unit hx,Corner.Mix.reading_unit hx]
  exact ⟨rfl,rfl⟩

theorem ring_eq (G : Ground H) (x : H) (hz : z ∈ patch) :
    Physical.ring x (net G z) (Loop.Ratio.radius z) =
      mutualInfo x (lower G z) (upper G z).commutant := by
  rw [Physical.ring,net,placed,placed,core_eq hz,hull_eq hz]
  rfl

theorem quarter_join (w : Seamless (planeNet G.net)) (hz : z ∈ patch) :
    let κ := Loop.Ratio.radius z
    join (net G z (north κ)) (net G z (south κ)) = net G z (north κ ∪ south κ) := by
  have h : Seamless (net G z) := w.placed (orbit_pos hz)
  have hc := crossed (ratio_mem hz) 0 (4*angleWidth) (8*angleWidth) (12*angleWidth)
  exact le_antisymm (join_le.mpr ⟨h.planar.isotone subset_union_left,
    h.planar.isotone subset_union_right⟩) (h.union_le hc.first hc.last hc.first_bounded hc.last_bounded)

def poleEnergy (G : Ground H) (x : H) (z : ℝ × ℝ) : ℝ :=
  let κ := Loop.Ratio.radius z
  let M := net G z
  Form.joint (M (north κ)) (M (south κ)) x G.vacuum +
    Form.exterior (lower G z) (upper G z) x G.vacuum -
    ‖x‖^2 * (mutualInfo G.vacuum (M (north κ)) (M (south κ)) + Physical.ring G.vacuum M κ) -
    Form.corner M (Physical.outer κ) (Physical.inner κ) x G.vacuum

theorem pole_expansion (w : Seamless (planeNet G.net)) (hg : Rotations G ξ)
    (hx : ‖ξ T‖ = 1) (hz : z ∈ patch)
    (he : truncateRail (upper G z) (lower G z) = planeNet G.net (annulus z)) :
    poleEnergy G (ξ T) z = poleValue (ξ T) (net G z) (Loop.Ratio.radius z) -
      poleValue G.vacuum (net G z) (Loop.Ratio.radius z) +
      pole (Corner.disk G (ξ T) (z.1-z.2)) (Corner.disk G (ξ T) (z.1+z.2))
        (arcCost G (ξ T) z) := by
  obtain ⟨h₁,h₂⟩ := quarter_pair hg hz T
  obtain ⟨h₃,h₄⟩ := long_pair hg hz T
  obtain ⟨h₅,h₆⟩ := cap_pair G hx z
  dsimp only [poleEnergy,Form.joint,Form.exterior,Form.corner,pole]
  rw [Read.Mix.value_unit hx,Read.Mix.value_unit hx,hx,one_pow,Read.Mix.direction_unit hx,
    quarter_join w hz,quarter_cost hg hz T,annulus_eq G hz,he,h₁,h₂,h₃,h₄,h₅,h₆,
    poleValue,poleValue,ring_eq G (ξ T) hz]
  unfold info
  ring

def table (G : Ground H) (x : H) (z : ℝ × ℝ) (n : ℕ) : ℝ :=
  Quiet.reading (poleEnergy G x z) (slotEnergy G x z n) n

def raw (G : Ground H) (x : H) (z : ℝ × ℝ) (n : ℕ) : ℝ :=
  Quiet.field (poleValue x (net G z)) (increment x (net G z)) n (Loop.Ratio.radius z)

def reference (G : Ground H) (z : ℝ × ℝ) (n : ℕ) : ℝ :=
  Quiet.field (poleValue G.vacuum (planeNet G.net)) (increment G.vacuum (planeNet G.net))
    n (Loop.Ratio.radius z)

def change (G : Ground H) (x : H) (z : ℝ × ℝ) (n : ℕ) : ℝ :=
  ends (Corner.disk G x (z.1-z.2)) (Corner.disk G x (z.1+z.2)) (arcCost G x z) (Loop.arc n)

theorem table_expansion (w : Seamless (planeNet G.net)) (hg : Rotations G ξ)
    (hx : ‖ξ T‖ = 1) (hΩ : ‖G.vacuum‖ = 1) (hz : z ∈ patch) (hn : 0 < n)
    (hs : PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun u => orbit z • u))
    (he : truncateRail (upper G z) (lower G z) = planeNet G.net (annulus z)) :
    table G (ξ T) z n = raw G (ξ T) z n - reference G z n + change G (ξ T) z n := by
  have hv : raw G G.vacuum z n = reference G z n :=
    scale_field hΩ (orbit_pos hz) hs (ratio_mem hz) n
  rw [← hv]
  exact corrected hn (pole_expansion w hg hx hz he) (fun _ _ hk => slot_expansion hg hx hz hn hk)

open Loop.Time

theorem ae_expansion [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source G τ V) (hg : Rotations G ξ) (hx : ‖ξ T‖ = 1) (hn : 0 < n)
    (hs : ∀ s : ℝ, 0 < s → PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun u => s • u))
    (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ patch → table G (ξ T) (θ,r) n =
      raw G (ξ T) (θ,r) n - reference G (θ,r) n + change G (ξ T) (θ,r) n := by
  by_cases ht : θ ∈ belt
  · rw [ae_iff]
    refine ((countable_annulus q ht).mono ?_).measure_zero _
    intro r hr
    exact ⟨by by_contra h; exact hr fun hz => (h hz.2).elim,
      fun he => hr fun hz =>
        table_expansion ⟨q.planar,q.circles⟩ hg hx q.unit hz hn (hs _ (orbit_pos hz)) he⟩
  exact .of_forall fun _ hz => (ht hz.1).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table
