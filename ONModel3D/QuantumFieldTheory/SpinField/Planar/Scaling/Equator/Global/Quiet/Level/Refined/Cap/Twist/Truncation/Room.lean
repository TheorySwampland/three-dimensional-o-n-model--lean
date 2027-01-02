module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Local.Room
import Mathlib.Tactic.Linarith

/-! Every closed annular point has a full coarse-step neighborhood inside each observing algebra. The whole annulus and all smaller neighborhoods are included as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Surface (State)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω y : H} {f : H → ℝ}
    {s κ δ i o : ℝ} {c : ℂ}

local notation "W" => placed (planeNet G.net) s

open Cap.Window (ring Room)

local notation "δ₀" => step t (level L)
local notation "T₀" => ring c i o
local notation "B₁" => W (ball c (b/radius L))
local notation "B₂" => VonNeumannAlgebra.commutant (W (ball c (b*radius L)))

theorem observe {T : Set ℂ} {B : VonNeumannAlgebra H} (m : Seamless M) (hδ : 0 < δ)
    (h : Twist.Belt.Local.Room M T B (δ/4)) :
    Room M T B ∧ ∀ z ∈ closure T, M (ball z δ) ≤ B := by
  have hh : ∀ z ∈ closure T, M (ball z δ) ≤ B := fun z hz =>
    (m.planar.isotone (ball_subset_ball (by linarith only [hδ] : δ ≤ 100*(δ/4)))).trans
      (h.around z hz)
  refine ⟨⟨h.base,?_⟩,hh⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with d hd z hz
  exact (m.planar.isotone (ball_subset_ball (le_of_lt hd))).trans (hh z hz)

theorem Data.room (h : Data G y s κ t c b j L i o f P) (m : State G y s) :
    (Room W T₀ B₁ ∧ ∀ z ∈ closure T₀, W (ball z δ₀) ≤ B₁) ∧
    (Room W T₀ B₂ ∧ ∀ z ∈ closure T₀, W (ball z δ₀) ≤ B₂) := by
  have hm := m.net.placed m.scale
  obtain ⟨h₁,h₂⟩ := Twist.Belt.Local.room hm h.pair h.range h.separation
    (show 4*(δ₀/4) ≤ δ₀ by linarith)
  exact ⟨observe hm h.pair.step h₁,observe hm h.pair.step h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
