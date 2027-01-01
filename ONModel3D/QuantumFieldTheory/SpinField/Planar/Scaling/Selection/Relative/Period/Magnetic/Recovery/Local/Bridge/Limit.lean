module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Bridge.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Outward
import Mathlib.Tactic.Linarith

/-! Convergence of each moving measurement in the original senses required by the stationary cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge

open Network Network.Flow Finset Filter
open Flow.Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Group3 Signed bits)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Nonempty A]
    {F : Network.Flow.Frame κ} {q v u s b γ : ℝ} {η : Wide} {n : ℕ}
    {a : Critical.Spacing} {H : Family → Jet ℂ (n+1)}
    {D : Word.Data n} {P : Family → Jet ℂ n} {Q : Probes n F u}
    {ρ : Group3 →* Equiv.Perm A} {Θ : Type} [Fintype Θ] {m : ℕ} {Δ σ b' : ℝ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)
open Full.Step (Control depthJet compressed localJet normalized)
open Iterate (along run)
open Level (track raw ordinary)
open Pattern (graph)

set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {M M' : ℕ}
    {hn : n ≤ M} {hn' : n+1 ≤ M'}
    {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {ψ' : QuotientRing ι Z M' →ₐ[ℝ] RealJet (n+1)}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A → Mass F u} {Y B : A → Mass F u}
    (C : Full.Step.Control S K ρ hn ψ o y) (C' : Full.Step.Control S K ρ hn' ψ' o y)
    (G : Report.Region S.grading u q S.r b') (hb : 1 < b')
    (hu : S.Branch (Magnetic.Initial.Orbit.project ρ) Y U)
    (hs : Stable S (Magnetic.Initial.Orbit.project ρ) Y B U)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (h : Seed.Aperture F q v u s b a) (V : Values n (Mass F q))
    (h₁ : ∀ i, s ≤ ((Full.layout S).scale i).val) (hs₀ : s ≤ 1)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n))

local notation "hq" => h.margin.inner.trans (h.margin.outer.trans S.region.small)
local notation "hqu" => le_of_lt (h.margin.inner.trans h.margin.outer)
local notation "P₀" => exteriorRead hn ψ S.protect hq S.η o y
local notation "P₁" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "P₂" => exteriorRead hn' ψ' S.protect S.region.small S.η o y
local notation "R" => Full.printed ψ S.η o y
local notation "R'" => Full.printed ψ' S.η o y
local notation "Ω" => openTest hn ψ S.protect S.region.small S.η o y
local notation "F₀" => run (along (S.action (Magnetic.Initial.Orbit.project ρ)) y) B
local notation "T₀" => h.margin.total S.η S.protect hq V
local notation "C₀" => C.measured G hu hs hz h.margin V h₁ hs₀ w L
local notation "G₀" => (fun j => Full.derivative S K hn ψ (F₀ j))
local notation "G₁" => (fun j => compressed S ρ hn ψ y (F₀ j))

variable {X : A → Mass F q} {D₀ : Values n (A → Mass F u)}
    (hX : normalized ρ S.η X) (hB : normalized ρ S.η B)
    (hw : widen (le_of_lt (h.margin.inner.trans h.margin.outer)) S.η ∘ X = B)
    (hr : Word.Rule F (Full.printed ψ S.η o y) (Full.printed ψ' S.η o y) D) (hV : Word.Recognizes (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) D V)
    (hf : ∀ g, Color.act g V = V) (hR : Link.Resolves (exteriorRead hn ψ S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) S.η o y) S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V)
    (hi : Initial ρ v (Full.printed ψ S.η o y) (exteriorRead hn ψ S.protect S.region.small S.η o y) D S.η X (h.margin.total S.η S.protect (h.margin.inner.trans (h.margin.outer.trans S.region.small)) V) D₀)

local notation "N₀" => track S K hqu G X
local notation "D₁" => ordinary S K hqu G h.margin hq h₁ V X D₀
local notation "W₀" => depthJet S G ρ hn ψ y B X
local notation "W₁" => (fun j => expand hn ψ (F₀ j))
local notation "W₂" => (fun j => expand hn' ψ' (F₀ j))
local notation "A₀" => (fun j => h.margin.forcing S.η S.protect hq V (W₀ j)
  (Full.layout S) h₁ (Full.probability K))
local notation "E₀" => Limit.orbit C₀ G₀ G₁ A₀ D₀

local notation "p₁" => (fun j => insertion S.η S.protect S.region.small h.margin.positive_outer (W₁ j) w Ω L)
local notation "g₁" => (fun j => h.margin.gapRead S.region.small hs₀ S.η S.protect V (W₀ j) w Ω L)
local notation "z₁" => (fun j => graph S.η S.protect S.region.small h.margin.positive_outer w (W₁ j))
local notation "z₂" => (fun j => graph S.η S.protect S.region.small h.margin.positive_outer w (W₂ j))
local notation "b₁" => (fun j => L (Jet.dot n (pair (P₂ Placement.empty) (z₂ j))))
local notation "z₃" => graph S.η S.protect S.region.small h.margin.positive_outer w (expand hn ψ (U ∘ y))
local notation "z₄" => graph S.η S.protect S.region.small h.margin.positive_outer w (expand hn' ψ' (U ∘ y))
local notation "b₀" => L (Jet.dot n (pair (P₂ Placement.empty) z₄))

omit [Nonempty A] [Fintype A] in
theorem graph_limit {w : Letter.Pattern A} (hu : u < 1/2) (h₀ : 0 < u)
    (hA : 1 ≤ F.protect) {W : ℕ → Values n (A → Mass F u)} {Z : Values n (A → Mass F u)}
    (hW : Tendsto W atTop (𝓝 Z)) :
    Tendsto (fun j => graph η hA hu h₀ w (W j)) atTop (𝓝 (graph η hA hu h₀ w Z)) := by
  refine tendsto_multiply (U := fun j i => letter (W j) (Probe.labels w i))
    (W := fun i => letter Z (Probe.labels w i))
    (((chamber F h₀ w.1 0).layout hu).product η hA hu).cont (fun i l => ?_)
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW l) _

include hu hs

include C in
omit [Nonempty A] in
theorem pack_limit : Tendsto z₁ atTop (𝓝 z₃) :=
  graph_limit S.region.small h.margin.positive_outer S.protect
    ((C.trajectory hu hs).expand_limit hn ψ)

include C' in
omit [Nonempty A] in
theorem high_limit : Tendsto b₁ atTop (𝓝 b₀) := by
  have hh : Tendsto z₂ atTop (𝓝 z₄) := graph_limit S.region.small h.margin.positive_outer S.protect
    ((C'.trajectory hu hs).expand_limit hn' ψ')
  let T := L.comp ((Jet.dot (F := ℂ) n).restrictScalars ℝ)
  have he := ((probe (P₂ Placement.empty) T).continuous.tendsto _).comp hh
  simp only [Function.comp_def,probe_apply] at he
  exact he

theorem probe_limit (i : Site) :
    Tendsto (fun j => p₁ j i) atTop (𝓝 (Cell.probe C₀ i)) :=
  Probe.insertion_limit S.η S.protect S.region.small h.margin.positive_outer
    (expand hn ψ (U ∘ y)) w Ω L ((C.trajectory hu hs).expand_limit hn ψ) i

theorem gap_limit (i : Site) :
    Tendsto (fun j => g₁ j i) atTop (𝓝 (Cell.gap C₀ i)) :=
  h.margin.gap_limit S.region.small hs₀ S.η S.protect V w Ω L
    (C.depth_limit G hu hs X) i

omit hu hs in
theorem level_base (l d : ℕ) : Grid.level l d 0 = d := by
  rw [Grid.level,pow_zero,mul_one]
  omega

omit hu hs in
theorem increasing {l : ℕ} (hl : Odd l) (hl₀ : 1 < l) (d j : ℕ) :
    box (Grid.level l d 0) ⊆ box (Grid.level l d j) := by
  rw [level_base]
  have he := Grid.level_eq hl d j
  have hh : Grid.edge d ≤ Grid.edge (Grid.level l d j) := by
    rw [he]
    exact le_mul_of_one_le_right (Grid.edge_pos _).le
      (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.one_le_of_lt hl₀)))
  intro i hi
  rw [Grid.edge,Grid.edge] at hh
  exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hi).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Bridge
end
