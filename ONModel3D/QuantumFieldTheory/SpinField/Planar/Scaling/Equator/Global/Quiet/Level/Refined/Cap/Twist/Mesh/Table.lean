module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Price
import Mathlib.Tactic.Linarith

/-! Test one common circular chart at a sufficiently small mesh.
The commutation condition uses a fixed slightly larger disk for
every choice of the mesh and every bounded preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh

open Set Metric
open Refined.Cell (tile tile_mem code code_mem algebra Resolves Fine)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {V E : Set ℂ} {r b q p u t c : ℝ} {N k n j : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}

open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter

structure Input (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) : Prop where
  net : Seamless M
  unit : ‖Ω‖ = 1
  cyclic : ∀ A, IsOpen A → Set.Nonempty A → Cyclic (M A) Ω
  exterior : ExteriorFinite Ω M
  detects : Read.Dyadic.Detects M Ω

theorem physical {G : Ground H} {τ : ℕ → ℝ} {L : Filter Light.Index}
    (g : Lower.Source G τ L) (hc : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hf : ExteriorFinite G.vacuum (planeNet G.net))
    (hv : Read.Dyadic.Detects (planeNet G.net) G.vacuum) :
    Input (planeNet G.net) G.vacuum :=
  ⟨⟨g.planar,g.circles⟩,hΩ,Strong.Chord.cyclic g hc,hf,hv⟩

structure Table (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (V : Set ℂ) (q b : ℝ)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) : Prop where
  chart : Cell.Chart M V D
  circles : ∀ i, Circles (frontier (D i))
  positive : 0 < b
  fine : Fine (tile V D) (b/8)
  tested : Parity.Tested (algebra M V D) x Ω (Cell.apart (tile V D) (3*(b/8))) f
  inside : Reading.Inside M V x Ω (ball 0 q)

def outside (M : Set ℂ → VonNeumannAlgebra H) (u : ℝ) := M (ball 0 (1-u/16))

local notation "V₀" => Exact.outer q u t
variable [TopologicalSpace.SeparableSpace H]

theorem Setting.table (s : Setting M k N p q u t c) (h : Input M Ω)
    (d : Listing V₀ D) (hb : 0 < b) (hu : b ≤ u/8)
    (hf : Fine (tile V₀ D) (b/8/4)) {Y : H →L[ℂ] H}
    (hy : Y ∈ (outside M u).commutant) (hx : ‖Y Ω‖ = 1) :
    ∃ f, Table M (Y Ω) Ω V₀ q b D f := by
  have hv := s.strip.positive
  have hi : V₀ ⊆ ball 0 (1-u/16) := ball_subset_ball (by linarith only [hv,s.margin.2])
  have ha (z) (hz : z ∈ V₀) : Y ∈ (M (ball z (2*(b/8)))).commutant := by
    refine anti (h.net.planar.isotone ?_) hy
    intro w hw
    rw [mem_ball] at hw ⊢
    linarith only [hv,s.margin.2,mem_ball.mp hz,dist_triangle w z 0,hu,hw]
  have g := d.chart h.net isOpen_ball isBounded_ball
  obtain ⟨f,ht⟩ := tested g ⟨0,mem_ball_self s.radius⟩ (Circles.ball 0 s.radius)
    d.circles h.cyclic h.detects h.unit (by linarith only [hb]) hf Y ha hx
  exact ⟨f,g,d.circles,hb,fun i z hz w hw =>
    (hf i z hz w hw).trans (by linarith only [hb]),ht,
    inside h.net h.cyclic h.exterior h.unit (s.strip.core.trans_le s.strip.order)
      s.margin.1 Y (anti (h.net.planar.isotone hi) hy) hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Mesh
end
