module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Anchor.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the real row of the starting crossing edge.
The signed combination is priced before taking its absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First

open Set Metric
open Refined.Piece (Edge edge amount Price)
open Refined.Clearance (Family Fine)
open Cap.Twist.Packet (east north supports Grid Shape)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open scoped ENNReal

variable {s w r A C : ℝ} {p c z : ℂ} {N S T O : Set ℂ}
    {K L : Finset (ℂ × ℝ)} {i j : ℂ × ℝ} {m n : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {B : VonNeumannAlgebra H}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace

variable {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {U : Motion H} {ε : ℝ}
    {x₀ z₀ : Bool → H} {c₀ : Bool → ℝ}

open Refined.Cell (tile index Resolves algebra envelope sheets wide)
open Refined.Section (Named Mark Support)
open Refined.Dyadic (Original Spaced)
open Refined.Valuation (Strips)
open Refined.Boundary (paid Paid band_subset)
open Refined.Refinement (gap_x gap_y gap_z)

variable {κ : ℝ} {E : Set ℂ}
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {X Y Z : Finset (Finset ι)} {f : Bool → Finset (Finset ι) → ℝ}

local notation "V" => envelope κ
local notation "I" => index V D
local notation "J" => sheets κ s D

open Refined.Boundary (factor)
open Twist.Subchart (Frame)
open Cap.Survey (value)

def coefficient (n : ℕ) (A w s : ℝ) := 2 * factor n * rate (amount₀ A w s)

theorem nonneg (h : State M Ω U B κ s w A O p K) (n : ℕ) : 0 ≤ coefficient n A w s :=
  mul_nonneg (mul_nonneg zero_le_two (Boundary.factor_pos n).le) (rate_nonneg h.amount)

theorem State.estimate [TopologicalSpace.SeparableSpace H]
    (h : State M Ω U B κ s w A O p K)
    (d : Frame M Ω κ s D E O B) (he : Edge K E) (ho : Edge K O) (hi : E ⊆ O)
    (hd : w + 4*s ≤ (n:ℝ)*s) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    Anchor.Estimate u v (Survey.value M Ω κ s E O D) (coefficient n A w s) := by
  intro x z c hp hx
  choose f hf using fun i => d.measure (hx i) (hp i)
  have hh := h.difference (c₀ := c) hp hx d (fun i => (hf i).tested)
    hd he ho hi (fun i => (hf i).support)
  simp_rw [fun i => Survey.eq (hf i)]
  unfold Window.read
  rw [← Signal.scaled,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),coefficient]
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
