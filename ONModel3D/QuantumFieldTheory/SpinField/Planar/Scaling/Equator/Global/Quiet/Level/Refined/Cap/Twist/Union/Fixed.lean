module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Halo
import Mathlib.Tactic.Linarith

/-! Read the same table locally. The two principal rows use
their preselected auxiliary radii. The terminal entries use the
tangent disks and the empty inner region. -/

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

theorem region (g : Mesh.Setting M k N p q u t (1/16)) : V₀ ⊆ ball 0 1 :=
  ball_subset_ball (g.margin.2.trans (sub_le_self _ (by linarith only [g.strip.positive])))

theorem shorten (h : Layer.Buffer V E p) (he : s ≤ p) : Layer.Buffer V E s :=
  fun _ hx _ hy => he.trans (h _ hx _ hy)

namespace Marked

variable (w : Marked (planeNet G.net) G.vacuum κ s D k N p q u t i o)
include w

theorem principal (g : g₀) (h : Roots M₀ κ p q u δ i o R)
    (hb : 20*s ≤ 32*δ b) :
    Layer.Fixed M₀ G.vacuum κ s D V₀ I₀ E₀ O₀ := by
  have x := h.pair b
  have hs := Layer.main w.chart.net x g.toSetting.radius
    (by linarith only [g.toSetting.margin.2,g.strip.positive,Cell.chart_large w.ratio])
    (outer_lt h g.toSetting b).le (g.cores b).first (g.roots b)
  obtain ⟨h₁,h₂⟩ := Layer.root x
  obtain ⟨hi,he,ho⟩ := w.roots b
  exact ⟨w.toDisplay,hs,w.outer,hi,he,ho,region g.toSetting,shorten h₁ hb,shorten h₂ hb⟩

theorem terminal [TopologicalSpace.SeparableSpace H] (m₀ : Lower.Source G τ V₁)
    (hd : Cell.Dilates G) (g : g₀) (r : Fence.Layout k N p q u t κ)
    (hs : 20*s ≤ u/1024) (hj : j < count k N) (b : Bool) :
    Layer.Fixed M₀ G.vacuum κ s D V₀ ∅ (Exact.piece k p q N j true b t) O := by
  have hh := Radius.disk m₀ hd g.toSetting.radius r.base_pos (r.outer j)
  have hi := (r.gap_disk (j := j) (b := b)).subset
  have hl := Layer.terminal w.chart.net ((r.path j b).opened t r.index) hi (r.outer j)
    (g.choice.valid N le_rfl j true b) hh (g.shells j b)
  have he : Resolves A₀ D ∅ := ⟨isOpen_empty,empty_subset _,fun _ => .inr (by simp)⟩
  exact ⟨w.toDisplay,hl,w.outer,he,w.node le_rfl hj true b,w.last hj,region g.toSetting,
    Layer.empty _ _,shorten r.margin hs⟩

theorem catalogue [TopologicalSpace.SeparableSpace H] (m₀ : Lower.Source G τ V₁)
    (hd : Cell.Dilates G) (g : g₀) (r : Fence.Layout k N p q u t κ)
    (h : Roots M₀ κ p q u δ i o R) (hs : 20*s ≤ u/1024) (hb : ∀ b, 20*s ≤ 32*δ b) :
    Layer.Catalogue M₀ G.vacuum κ s D k N p q u t i o (hood k N q u t) :=
  ⟨fun _ => w.principal g h (hb _),fun _ hj b => w.terminal m₀ hd g r hs hj b⟩

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
