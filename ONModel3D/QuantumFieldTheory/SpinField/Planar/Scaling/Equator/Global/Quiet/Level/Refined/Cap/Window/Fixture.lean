module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Fit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Resolve the same auxiliary disks at every finer scale.
The margin is fixed while the grid spacing tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric
open Refined.Cell (envelope index Resolves)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open Refined.Reading (Ordinary)
open scoped Classical

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {u s a b δ i o : ℝ} {c : ℂ}

def ring (c : ℂ) (i o : ℝ) := ball c o \ closure (ball c i)

structure Fixture (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (c : ℂ)
    (b δ i o a : ℝ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) : Prop where
  pair : Pair M u c b δ i o
  scale : 2*a ≤ δ
  mesh : Cap.Partition M x Ω u a D f
  core : Resolves (envelope u) D (ball c i)
  disk : Resolves (envelope u) D (ball c b)
  hull : Resolves (envelope u) D (ball c o)

namespace Fixture

variable (w : Fixture M x Ω u c b δ i o a D f)

include w in
theorem belt : Resolves (envelope u) D (ring c i o) :=
  w.hull.sdiff w.core

include w in
theorem margin : Margin (ball c b) (ring c i o) a :=
  Margin.annulus c (by linarith only [w.scale,w.pair.left.1,w.mesh.step])
    (by linarith only [w.scale,w.pair.right.1,w.mesh.step])

include w in
theorem trimmed :
    Measurement M x Ω u a (ball c b) (ring c i o) D
      (Refinement.restrict (index (envelope u) D (ring c i o)) f) :=
  ⟨⟨w.mesh.chart,w.mesh.ratio,w.mesh.step,w.mesh.small,w.mesh.fine,w.mesh.radial,
    w.disk,w.belt,w.margin,(Restricted.of_tested w.mesh.tested _).trim,
    Refinement.ignores_restrict _ _⟩,w.mesh.circles,w.mesh.small_tiles⟩

end Fixture

local notation "P" => placed (planeNet G.net) s

theorem fixture [TopologicalSpace.SeparableSpace H] (h : State G x s) (hΩ : ‖G.vacuum‖ = 1)
    (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum u)
    (g : Pair P u c b δ i o) (ha : 0 < a) (hd : 2*a ≤ δ) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (L : γ → Set ℂ) (l : Finset (Finset γ) → ℝ),
      Fixture P x G.vacuum u c b δ i o a L l := by
  let F : Fin 3 → Set ℂ := ![ball c i,ball c b,ball c o]
  have hr : ∀ j, Cap.Window u (F j) := by
    have hi := g.cuts.pos
    have hb := g.target.positive
    have h₁ := g.cuts.lower
    have h₂ := g.cuts.upper
    intro j
    fin_cases j
    · exact ⟨isOpen_ball,(ball_subset_ball (h₁.trans h₂).le).trans g.room,Circles.ball c hi⟩
    · exact ⟨isOpen_ball,(ball_subset_ball h₂.le).trans g.room,Circles.ball c hb⟩
    exact ⟨isOpen_ball,g.room,Circles.ball c (hb.trans h₂)⟩
  have hn := h.net.placed h.scale
  have hc : Cell.Chart P (envelope u) F := ⟨hn,isOpen_ball,isBounded_ball,
    fun j => (hr j).open_set,fun j => (hr j).inside,fun j => (hr j).circles.seam hn isClosed_frontier⟩
  obtain ⟨K,l,m⟩ := build h hΩ g.target.ratio hx ho ha (by linarith only [g.small,hd,ha]) hc
    (fun j => (hr j).circles)
  exact ⟨Reading.Labels 1 a K ⊕ Fin 3,inferInstance,inferInstance,
    Sum.elim (Reading.overlay 1 u a K) F,l,g,hd,m,m.chart.resolves (.inr 0),
    m.chart.resolves (.inr 1),m.chart.resolves (.inr 2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
