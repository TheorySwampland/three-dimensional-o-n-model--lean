module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition

/-! Box sums used before choosing the limiting smooth windows. All
weights are unnormalized. The error term in a local estimate is uniform
over the remote pair and is paid only after its endpoints are averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Split Triple Filter
open Fusion (Slope)

def vol (i : ℕ) := ((2:ℝ)^i)^3
def region (i : ℕ) := box (5*2^i/2)

theorem vol_pos (i : ℕ) : 0 < vol i := by unfold vol; positivity

def window (ν : State) (i : ℕ) (x t : Site) :=
  ∑ u ∈ region i, ∑ v ∈ region i, U ν x t u v

def sample (ν : State) (i k : ℕ) (s : Site) :=
  ∑ x ∈ region k, ∑ t ∈ region k, window ν i (x+s) (t+s)

def single (ν : State) (i j : ℕ) := (amp ν j)^2 / rate ν i
def cost (ν : State) (i k j : ℕ) := single ν i j / rate ν k

theorem single_pos {ν : State} (hν : IsFreeBoundaryState betaChi ν) (i j : ℕ) :
    0 < single ν i j := div_pos (pow_pos (amp_pos hν j) _) (rate_pos hν i)

theorem cost_pos {ν : State} (hν : IsFreeBoundaryState betaChi ν) (i k j : ℕ) :
    0 < cost ν i k j := div_pos (single_pos hν i j) (rate_pos hν k)

def Span (j : ℕ) (s : Site) := 3 * (2:ℝ)^j ≤ ‖s‖ ∧ ‖s‖ ≤ 24 * (2:ℝ)^j

def Pay (ρ : Slope) (ν : State) (K δ C ε : ℝ) (i : ℕ) (Y : Finset Site) : Prop :=
  δ * vol i ≤ Y.card ∧ Y ⊆ box (2^i) ∧
  ∀ {j : ℕ} {x t : Site} {L : ℝ}, Frame ρ ν K i j x t L →
    vol i * (∑ y ∈ Y, U ν x t y y) ≤
      rate ν i * (C * window ν i x t + ε * (vol i)^2 * L)

def Transfer (ρ : Slope) (ν : State) (K : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ i : ℕ in atTop, ∃ Y : Finset Site, Pay ρ ν K δ C ε i Y

structure Ready (ρ : Slope) (ν : State) (H K : ℝ) : Prop where
  first : ∀ {i j : ℕ} {x : Site}, i+8 ≤ j → Record ρ ν H i → Remote j x →
    Frame ρ ν K i j x x (single ν i j)
  second : ∀ {i k j : ℕ} {x t : Site}, i+8 ≤ j → k+8 ≤ j →
    Record ρ ν H i → Remote j x → Remote j t → ‖x-t‖ ≤ (2:ℝ)^(k+3) →
    Frame ρ ν K i j x t (cost ν i k j)

def One (ρ : Slope) (ν : State) (H : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    Record ρ ν H i → ∀ j : ℕ, i+8 ≤ j → ∀ x : Site, Remote j x →
      c * (vol i)^2 * single ν i j ≤ window ν i x x

def Lower (ρ : Slope) (ν : State) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ i k j : ℕ, N ≤ i → N ≤ k →
    i+8 ≤ j → k+8 ≤ j → Record ρ ν H i → Record ρ ν H k → ∀ s : Site, Span j s →
    c * (vol i)^2 * (vol k)^2 * cost ν i k j ≤ sample ν i k s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
end
