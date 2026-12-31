module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Choose a common sequence of measurements resolving two windows and their union and intersection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Set Metric Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Ratio (radius)
open Latitude (widths belt)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {A B E F : Set ℂ} {κ a s : ℝ} {v : ℕ → ℝ}

open Refined.Cell (Resolves index algebra envelope)
open Refined.Reading (Mesh Inside ClosedPair value)
open Refined.Surface (State Sample Sequence)
open Refined.Valuation (observed four)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable [TopologicalSpace.SeparableSpace H]

local notation "P" => placed (planeNet G.net) s

def Joint (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ) (A B : Set ℂ)
    (u : Set ℂ → ℝ) :=
  Measured M x Ω A B u ∧ Sample M x Ω κ a A (u A) ∧ Sample M x Ω κ a B (u B) ∧
    Sample M x Ω κ a (A ∩ B) (u (A ∩ B)) ∧ Sample M x Ω κ a (A ∪ B) (u (A ∪ B))

theorem joint (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (hk : κ ∈ Ioo (1:ℝ) 2) (ho : Reading.Ordinary P x G.vacuum κ)
    (he : Cap.Window κ E) (hf : Cap.Window κ F) (hc : ClosedPair P (envelope κ) E F)
    (hi : Inside P (envelope κ) x G.vacuum (E ∪ F))
    (hg : ∃ d : ℝ, 0 < d ∧ Cell.gap E F d) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ u, Joint P x G.vacuum κ a E F u := by
  let D : Bool → Set ℂ := fun b => if b then E else F
  have hw := h.net.placed h.scale
  have hd : ∀ b, Transverse.Circles (frontier (D b)) := by
    intro b; cases b
    · exact hf.circles
    exact he.circles
  have c : Cell.Chart P (envelope κ) D :=
    ⟨hw,isOpen_ball,isBounded_ball,by intro b; cases b <;> [exact hf.open_set; exact he.open_set],
      by intro b; cases b <;> [exact hf.inside; exact he.inside],
      fun b => (hd b).seam hw isClosed_frontier⟩
  obtain ⟨d,hd',hg⟩ := hg
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/24)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
    (eventually_lt_nhds (show 0 < d/16 by linarith only [hd'])).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with a ha hb ha'
  obtain ⟨K,g,m⟩ := Cap.build h hΩ hk hx ho ha (by linarith only [hb]) c hd
  have h₁ := m.chart.resolves (.inr true)
  have h₂ := m.chart.resolves (.inr false)
  have hg' : Cell.gap E F (16*a) :=
    fun z hz w hw => (show 16*a < d by linarith only [ha']).trans (hg z hz w hw)
  exact ⟨_,measured m.toMesh h₁ h₂ hc hi hg',m.sample h₁,m.sample h₂,
    m.sample (h₁.inter h₂),m.sample (h₁.union h₂)⟩

theorem sequence (h : State G x s) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (hk : κ ∈ Ioo (1:ℝ) 2) (ho : Reading.Ordinary P x G.vacuum κ)
    (he : Cap.Window κ E) (hf : Cap.Window κ F) (hc : ClosedPair P (envelope κ) E F)
    (hi : Inside P (envelope κ) x G.vacuum (E ∪ F))
    (hg : ∃ d : ℝ, 0 < d ∧ Cell.gap E F d) (ht : Tendsto v atTop (𝓝[>] 0)) :
    ∃ u : ℕ → Set ℂ → ℝ, ∀ᶠ n in atTop, Joint P x G.vacuum κ (v n) E F (u n) := by
  let u n := if hu : ∃ y, Joint P x G.vacuum κ (v n) E F y then hu.choose else 0
  refine ⟨u,?_⟩
  filter_upwards [ht.eventually (joint h hΩ hx hk ho he hf hc hi hg)] with n hn
  unfold u
  rw [dite_eq_left hn]
  exact hn.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
