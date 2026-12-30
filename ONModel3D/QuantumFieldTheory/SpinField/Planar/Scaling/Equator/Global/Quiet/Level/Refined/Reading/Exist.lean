module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Detect
import Mathlib.Tactic.Linarith

/-! Construct the finite expansion from local measurements on
regular transverse cuts. The geometric separation and duality
conditions are handled before the primitive is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open Loop.Time Filter MeasureTheory
open Loop.Ratio (radius)
open Refined.Cell (envelope)
open scoped ENNReal Classical Topology

theorem atoms (w : Seamless M) (hx : ‖x‖ = 1) (h : Detects M x)
    (n : ℕ) (hκ : κ ∈ Ioo (1:ℝ) 2) (ha : 0 < a)
    {K : Finset ℂ} (hk : Covers κ a K) :
    FiniteAtoms M x κ a (overlay n κ a K) :=
  Transverse.finite_of_geometry (chart w n hκ ha K)
    (Transverse.Circles.ball 0 (Cell.chart_pos hκ)) (overlay_circles n hκ ha K)
    (by linarith only [ha]) (hk.fine n hκ) hx (h (by linarith only [ha]))

variable [TopologicalSpace.SeparableSpace H]

theorem construct (w : Seamless (planeNet G.net)) (hΩ : ‖G.vacuum‖ = 1)
    (hs : Corner.Circles G) (hz : z ∈ Loop.patch)
    (hx : ‖x‖ = 1) (ho : Ordinary (Table.net G z) x G.vacuum (radius z))
    (h : Detects (Table.net G z) x) (hv : Detects (Table.net G z) G.vacuum)
    (hc : Clear n a) {K : Finset ℂ} (hk : Covers (radius z) a K) :
    ∃ g, Mesh (Table.net G z) x G.vacuum (radius z) a (overlay n (radius z) a K) g := by
  have hh := ratio_mem hz
  have ht := orbit_pos hz
  have hw : Seamless (Table.net G z) := w.placed ht
  have ha := hc.pos
  have he := chart hw n hh ha K
  have hi := he.actual hΩ ⟨0,mem_ball_self (Cell.chart_pos hh)⟩ ht w hs
  exact exists_mesh he hh ha hc.small (hk.coarse n hh ha) hi hx ho
    (atoms hw hx h n hh ha hk) (atoms hw hΩ hv n hh ha hk)

def Expansion (G : Ground H) (x : H) (z : ℝ × ℝ) (n : ℕ) (a : ℝ) : Prop :=
  let κ := radius z
  ∃ K : Finset ℂ, Covers κ a K ∧
    ∃ g : Finset (Finset (Labels n a K)) → ℝ,
      Mesh (Table.net G z) x G.vacuum κ a (overlay n κ a K) g ∧
      let u := value (Table.net G z) x G.vacuum κ a (overlay n κ a K) g
      Table.table G x z n =
        Table.ends (u (core κ)) (u (hull κ)) (arcMean n u κ) (Loop.arc n)

theorem expansion (w : Seamless (planeNet G.net)) (hΩ : ‖G.vacuum‖ = 1)
    (hs : Corner.Circles G) (hz : z ∈ Loop.patch)
    (hg : Rotations G ξ) (hx : ‖ξ T‖ = 1)
    (ho : Ordinary (Table.net G z) (ξ T) G.vacuum (radius z))
    (h : Detects (Table.net G z) (ξ T)) (hv : Detects (Table.net G z) G.vacuum)
    (hn : 0 < n) (hc : Clear n a) (he : ExactAt (Table.net G z) (radius z) n) :
    Expansion G (ξ T) z n a := by
  obtain ⟨K,hk⟩ := covers (radius z) hc.pos
  obtain ⟨g,hg'⟩ := construct w hΩ hs hz hx ho h hv hc hk
  have hd := display (w.placed (orbit_pos hz)) n (ratio_mem hz) hc.pos K
  exact ⟨K,hk,g,hg',hg'.decomposition hg hz hn hc hd he⟩

variable {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem almost_expansion (q : Lower.Source G τ V) (hm : Cell.Dilates G)
    (hs : Corner.Circles G) (hg : Rotations G ξ) (hx : ‖ξ T‖ = 1)
    (ho : ∀ z ∈ Loop.patch, Ordinary (Table.net G z) (ξ T) G.vacuum (radius z))
    (h : ∀ z ∈ Loop.patch, Detects (Table.net G z) (ξ T))
    (hv : ∀ z ∈ Loop.patch, Detects (Table.net G z) G.vacuum) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch → ∀ n : ℕ, 0 < n →
      ∀ᶠ a in 𝓝[>] (0:ℝ), Expansion G (ξ T) (θ,r) n a := by
  filter_upwards [almost_exact q hm θ] with r he hz n hn
  filter_upwards [eventually_clear hn] with a ha
  exact expansion ⟨q.planar,q.circles⟩ q.unit hs hz hg hx (ho _ hz) (h _ hz) (hv _ hz)
    hn ha (he hz n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
