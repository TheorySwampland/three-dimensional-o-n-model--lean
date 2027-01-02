module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Sample
import Mathlib.Tactic.Linarith

/-! Realize the local expression at each disk. This includes a
full-sector representative and a test on every normalized quarter
pair, at precisely the mesh used for the common cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union

open Set Metric
open Refined.Cell (envelope Resolves tile)
open Refined.Transverse (Circles)
open Refined.Refinement (Extends joined combined)
open Twist.Mesh (Input Listing)
open Twist.Subchart (Display clip)

variable {ι η : Type} [DecidableEq ι] [Fintype ι] [DecidableEq η] [Fintype η]
    {D : ι → Set ℂ} {L : η → Set ℂ} {V E : Set ℂ}
    {κ s p q u t a : ℝ} {k N n j m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {i o δ R : Bool → ℝ}

local notation "A₀" => envelope κ
local notation "V₀" => Exact.outer q u t

open Fence (hood enlarged)
open Twist.Fan (angle)
open Refined.Dyadic (step)
variable {b : Bool}

local notation "E₀" => ball (0:ℂ) (rad p q b)
local notation "I₀" => ball (0:ℂ) (i b)
local notation "O₀" => ball (0:ℂ) (o b)
local notation "E₁" => Exact.piece k p q N j true b t
local notation "O" => hood k N q u t j
local notation "A" => enlarged k N q u t j
local notation "W" => clip V₀ D
local notation "s₀" => step a n

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Loop.Time Filter

variable {G : Ground H} {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {K : Submodule ℂ H} {U : Motion H} {d : ℝ}

local notation "M₀" => planeNet G.net
local notation "g₀" => Dome.Chart M₀ k N p q u t (1/16) Fence.span i

variable [TopologicalSpace.SeparableSpace H] {I O' : Set ℂ} {B : VonNeumannAlgebra H}

theorem actual (m : Input M Ω) (f : Reservoir.Charts M Ω U K d)
    (w : Layer.Fixed M Ω κ s D V I E O') (hi : Band.Gap I E) (ho : Band.Gap E O')
    (u₀ : Cyclic B Ω) (v₀ : Cyclic B.commutant Ω) (hb : conjugate U B = B)
    (hl : M O' ≤ B) (hm : ∀ p ∈ O', M (ball p (2*(s/8))) ≤ B)
    (hp : Rail.Prices (M I) (M E) (M O') Ω) :
    ∃ y, Price.Actual u₀ v₀ (Layer.fee M Ω κ s D I E O') y ∧
      Series.Sample u₀ v₀ M κ s E (O' \ closure I) (M I) (M E) (M O') y := by
  have h₁ := w.frame m.detects ((m.net.planar.isotone sdiff_subset).trans hl)
    (fun _ hz => hm _ hz.1)
  obtain ⟨l,k⟩ := hi.ladder m ho
  obtain ⟨z,hz⟩ := h₁.actual u₀ v₀ f.fixed hb f.motion l k hl
    (m.net.planar.isotone (empty_subset _)) (m.net.planar.locality (by simp))
    hp (f.motion _) (f.motion _) (f.motion _)
  exact ⟨z,hz.actual,ι,inferInstance,inferInstance,D,h₁,hz⟩

theorem root (m : Input M₀ G.vacuum) (f : Reservoir.Charts M₀ G.vacuum U K d)
    (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (h : Roots M₀ κ p q u δ i o R)
    (w : Layer.Fixed M₀ G.vacuum κ s D V₀ I₀ E₀ O₀)
    (hs : s ≤ R b - o b)
    (u₀ : Cyclic (M₀ (ball 0 (R b))) G.vacuum)
    (v₀ : Cyclic (M₀ (ball 0 (R b))).commutant G.vacuum) :
    ∃ y, Price.Actual u₀ v₀ (Layer.rootFee M₀ G.vacuum κ s D p q i o b) y ∧
      Series.Sample u₀ v₀ M₀ κ s E₀ (Window.ring 0 (i b) (o b))
        (M₀ I₀) (M₀ E₀) (M₀ O₀) y := by
  have x := h.pair b
  have h₁ := x.cuts.pos
  have h₂ := x.cuts.lower
  have h₃ := x.cuts.upper
  refine actual m f w (Band.concentric 0 h₁ h₂) (Band.concentric 0 (h₁.trans h₂) h₃)
    u₀ v₀ (f.motion _) (m.net.planar.isotone (ball_subset_ball (h.room b).le)) ?_
    ⟨Rail.disk m.net hc hr _ h₁ h₂,Rail.disk m.net hc hr _ (h₁.trans h₂) h₃,
      Rail.disk m.net hc hr _ h₁ (h₂.trans h₃)⟩
  intro x hx
  refine m.net.planar.isotone ?_
  intro z hz
  exact mem_ball.mpr (by
    linarith only [dist_triangle z x 0,mem_ball.mp hz,
      mem_ball.mp hx,w.step,hs])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
