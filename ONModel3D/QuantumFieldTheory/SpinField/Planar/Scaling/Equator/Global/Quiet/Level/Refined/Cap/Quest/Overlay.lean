module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Reading
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! One chart resolving both auxiliary pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

open scoped Classical
local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]
    {u : Cyclic B G.vacuum} {v : Cyclic B.commutant G.vacuum}

theorem overlay (h : State G y s) (hΩ : ‖G.vacuum‖ = 1)
    (hy : ‖y‖ = 1) (ho : Reading.Ordinary P y G.vacuum κ)
    (g : Pair P κ c b δ i o) (g' : Pair P κ c b δ' i' o')
    (ha : 0 < a) (hd : 2*a ≤ δ) (hd' : 2*a ≤ δ') :
    ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (L : γ → Set ℂ) (l : Finset (Finset γ) → ℝ),
      Fixture P y G.vacuum κ c b δ i o a L l ∧ Fixture P y G.vacuum κ c b δ' i' o' a L l := by
  let F : Fin 5 → Set ℂ := ![ball c i,ball c b,ball c o,ball c i',ball c o']
  have hr : ∀ j, Cap.Window κ (F j) := by
    have hi := g.cuts.pos
    have hb := g.target.positive
    have h₁ := g.cuts.lower
    have h₂ := g.cuts.upper
    have h₃ := g'.cuts.lower
    have h₄ := g'.cuts.upper
    intro j
    fin_cases j
    · exact ⟨isOpen_ball,(ball_subset_ball (h₁.trans h₂).le).trans g.room,Circles.ball c hi⟩
    · exact ⟨isOpen_ball,(ball_subset_ball h₂.le).trans g.room,Circles.ball c hb⟩
    · exact ⟨isOpen_ball,g.room,Circles.ball c (hb.trans h₂)⟩
    · exact ⟨isOpen_ball,(ball_subset_ball (h₃.trans h₄).le).trans g'.room,Circles.ball c g'.cuts.pos⟩
    exact ⟨isOpen_ball,g'.room,Circles.ball c (hb.trans h₄)⟩
  have hn := h.net.placed h.scale
  have hc : Cell.Chart P (envelope κ) F := ⟨hn,isOpen_ball,isBounded_ball,
    fun j => (hr j).open_set,fun j => (hr j).inside,fun j => (hr j).circles.seam hn isClosed_frontier⟩
  obtain ⟨K,l,m⟩ := build h hΩ g.target.ratio hy ho ha (by linarith only [g.small,hd,ha]) hc
    (fun j => (hr j).circles)
  exact ⟨Reading.Labels 1 a K ⊕ Fin 5,inferInstance,inferInstance,
    Sum.elim (Reading.overlay 1 κ a K) F,l,
    ⟨g,hd,m,m.chart.resolves (.inr 0),m.chart.resolves (.inr 1),m.chart.resolves (.inr 2)⟩,
    g',hd',m,m.chart.resolves (.inr 3),m.chart.resolves (.inr 1),m.chart.resolves (.inr 4)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
