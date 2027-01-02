module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Formula
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Adjoin the annular sublevels to an ordinary physical partition. The observed disks and their exact radii stay fixed throughout the refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Refined.Cell (tile anchor anchor_mem envelope Resolves index sheets wide)
open Refined.Valuation (edge)
open Refined.Refinement (Length restrict ignores_restrict mem_live)
open Refined.Section (Axis)
open Refined.Reading (axisCenter)
open Refined.Congruence (LevelIndex Scene Priced original straight_rule drawnAt straight Drawn)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Cap.Window (ring Fixture middle)
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {c : ℂ} {s a m b R u t C r i o δ η : ℝ} {σ : Bool}
    {K : Finset (ℂ × ℝ)}

local notation "T" => ring c i o
local notation "E" => ball c b
local notation "P" => placed (planeNet G.net) t

structure Setup (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (c : ℂ)
    (b δ i o a m : ℝ) (σ : Bool) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  D : ι → Set ℂ
  f : Finset (Finset ι) → ℝ
  fixture : Fixture M x Ω u c b δ i o a D f
  rays : Rays (envelope u) D c b σ m

attribute [instance] Setup.finite Setup.dec

theorem build [TopologicalSpace.SeparableSpace H] (h : Scene G x t u)
    (g : Pair P u c b δ i o) (hn : Narrow b i o) (ha : 0 < a) (hd : 2*a ≤ δ)
    (hm : 0 < m) (σ : Bool) :
    Nonempty (Setup P x G.vacuum u c b δ i o a m σ) := by
  let F : (Fin 3 ⊕ LevelIndex m) → Set ℂ :=
    Sum.elim ![ball c i,ball c b,ball c o]
      (fun j => layer (envelope u) c b σ (axisCenter j.1) (j.2.val*m))
  have hr : ∀ j, Cap.Window u (F j) := by
    rintro (j|⟨l,j⟩)
    · fin_cases j
      · exact ⟨isOpen_ball,(ball_subset_ball (hn.lower.trans hn.upper).le).trans g.room,
          Circles.ball c hn.inside⟩
      · exact ⟨isOpen_ball,(ball_subset_ball hn.upper.le).trans g.room,Circles.ball c hn.positive⟩
      exact ⟨isOpen_ball,g.room,Circles.ball c hn.outside⟩
    apply window h.ratio hn.positive
    fin_cases l <;> simp [axisCenter,Axis]
  have hh := h.state.net.placed h.state.scale
  have hc : Cell.Chart P (envelope u) F := ⟨hh,isOpen_ball,isBounded_ball,
    fun j => (hr j).open_set,fun j => (hr j).inside,fun j => (hr j).circles.seam hh isClosed_frontier⟩
  obtain ⟨K,l,w⟩ := Cap.build h.state h.vacuum h.ratio h.unit h.ordinary ha
    (by linarith only [g.small,hd,ha]) hc (fun j => (hr j).circles)
  refine ⟨⟨Reading.Labels 1 a K ⊕ (Fin 3 ⊕ LevelIndex m),
    Sum.elim (Reading.overlay 1 u a K) F,l,⟨g,hd,w,w.chart.resolves (.inr (.inl 0)),
    w.chart.resolves (.inr (.inl 1)),w.chart.resolves (.inr (.inl 2))⟩,?_⟩⟩
  intro d hd k
  by_cases hk : (k:ℝ)*m ≤ 12
  · obtain ⟨j,rfl⟩ := Section.axis_index hd
    have hi : k ≤ ⌊12/m⌋₊ := Nat.le_floor ((le_div_iff₀ hm).mpr hk)
    exact w.chart.resolves (.inr (.inr (j,⟨k,Nat.lt_succ_of_le hi⟩)))
  rw [high hn.positive (by unfold upper; linarith only [hn.small,lt_of_not_ge hk])]
  exact (Section.full w.chart.open_base _).resolves

namespace Setup

variable (w : Setup M x Ω u c b δ i o a m σ)

def value := Cap.Window.middle u c b i o a w.D w.f

def alternate :=
  edge ((grid u m w.D c b σ).energy (restrict (index (envelope u) w.D T) w.f))
    (index (envelope u) w.D E) / 2

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
