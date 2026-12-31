module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Total
import Mathlib.Tactic.FinCases

/-! One partition resolves both edges, the disk and any extra
finite family of circular windows specified before taking the
measurements. The same primitive provides the symmetric reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Set Metric
open Cell (envelope Resolves Dilates)
open Surface (State Sample)
open Refined.Reading (Ordinary)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ} {x Ω : H}
    {κ a b i o s : ℝ}

structure Display (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (c : ℂ) (b a i o : ℝ)
    where
  toPair : Pair M κ c b a i o
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  D : ι → Set ℂ
  f : Finset (Finset ι) → ℝ
  mesh : Cap.Partition M x Ω κ a D f
  core : Resolves (envelope κ) D (ball c i)
  disk : Resolves (envelope κ) D (ball c b)
  hull : Resolves (envelope κ) D (ball c o)

attribute [instance] Display.finite Display.dec

namespace Display

variable (w : Display M x Ω κ c b a i o)

def reading := total M x Ω κ c b a i o w.D w.f

theorem sample [TopologicalSpace.SeparableSpace H] :
    Sample M x Ω κ a (ball c b) (part (M (ball c b)) x Ω w.reading) := by
  rw [reading,← w.toPair.value w.mesh.toMesh w.core w.disk w.hull]
  exact w.mesh.sample w.disk

end Display

local notation "P" => placed (planeNet G.net) s

variable [TopologicalSpace.SeparableSpace H] {γ : Type} [Fintype γ] [DecidableEq γ]
    {L : γ → Set ℂ}

theorem display (h : State G x s) (hΩ : ‖G.vacuum‖ = 1)
    (hx : ‖x‖ = 1) (ho : Ordinary P x G.vacuum κ)
    (g : Pair P κ c b a i o) (hl : ∀ j, Window κ (L j)) :
    ∃ w : Display P x G.vacuum κ c b a i o, ∀ j, Resolves (envelope κ) w.D (L j) := by
  let F : Fin 3 → Set ℂ := ![ball c i,ball c b,ball c o]
  let D := Sum.elim F L
  have hr : ∀ j, Window κ (D j) := by
    have hi := g.cuts.pos
    have hb := g.target.positive
    have h₁ := g.cuts.lower
    have h₂ := g.cuts.upper
    rintro (j|j)
    · fin_cases j
      · exact ⟨isOpen_ball,(ball_subset_ball (h₁.trans h₂).le).trans g.room,Transverse.Circles.ball c hi⟩
      · exact ⟨isOpen_ball,(ball_subset_ball h₂.le).trans g.room,Transverse.Circles.ball c hb⟩
      exact ⟨isOpen_ball,g.room,Transverse.Circles.ball c (hb.trans h₂)⟩
    exact hl j
  have hn := h.net.placed h.scale
  have hc : Cell.Chart P (envelope κ) D := ⟨hn,isOpen_ball,isBounded_ball,
    fun j => (hr j).open_set,fun j => (hr j).inside,fun j => (hr j).circles.seam hn isClosed_frontier⟩
  obtain ⟨K,f,m⟩ := build h hΩ g.target.ratio hx ho g.step g.small hc (fun j => (hr j).circles)
  exact ⟨⟨g,Refined.Reading.Labels 1 a K ⊕ (Fin 3 ⊕ γ),
    Sum.elim (Refined.Reading.overlay 1 κ a K) D,f,m,m.chart.resolves (.inr (.inl 0)),
    m.chart.resolves (.inr (.inl 1)),m.chart.resolves (.inr (.inl 2))⟩,
    fun j => m.chart.resolves (.inr (.inr j))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
