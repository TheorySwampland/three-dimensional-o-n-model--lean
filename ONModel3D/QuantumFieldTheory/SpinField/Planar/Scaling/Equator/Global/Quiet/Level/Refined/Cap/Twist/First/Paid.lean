module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.State
import Mathlib.Tactic.Linarith

/-! Pay for the three coordinates of the first grid in turn.
Each strip charge is evaluated by its named regions, so neither
the number of cells nor that of the ambient labels enters the cost. -/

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

open Refined.Section (Layers Lines)

local notation "B₀" => rate (amount₀ A w s) * ‖Signal.total c₀ z₀‖
local notation "G" => algebra M V D
local notation "W" => wide κ s D

namespace State

variable [TopologicalSpace.SeparableSpace H] (h : State M Ω U B κ s w A O p K)
    (he : Edge K E)
    (hp : ∀ i, Quarter.Pairs u v (x₀ i) (z₀ i) 1)
    (hx : ∀ i, ‖x₀ i‖ = 1)
    (d : Cell.Chart M (envelope κ) D) (o : Resolves (envelope κ) D O)
    (t : ∀ i, Restricted (algebra M (envelope κ) D) (x₀ i) Ω (wide κ s D)
      (index (envelope κ) D O) (f i))
include h he hp hx d o t

theorem four (hN : Named V D E (2*s) s 12 X)
    (hS : Named V D E (2*s) s 12 Y) (hT : Named V D E (2*s) s 12 Z)
    (hc : Valuation.Cut W (· ⊆ I O) X Y Z) :
    |Valuation.four (Signal.mix c₀ f) X Y Z| ≤ B₀ := by
  obtain ⟨N,hN,h₀⟩ := hN
  obtain ⟨S,hS,h₁⟩ := hS
  obtain ⟨T,hT,_⟩ := hT
  have hU := (hN.union hS).union hT
  have hV := hU.extend d (isClosed_closure (s := O))
    (fun _ hi => (o.piece (hc.valid hi)).trans subset_closure)
  have hl (i : Bool) := Section.value d ((t i).reads hc).1 hN hS hT
  rw [Signal.four]
  simp only [hl]
  refine h.assess he h₀ h₁ hN.resolves.opened hS.resolves.opened hT.resolves.opened
    hU.resolves.inside (hN.disjoint hS d hc.left) (hN.disjoint hT d hc.right) ?_ hV c₀ hp hx
  rw [mul_div_assoc]
  exact hS.far hT d hc.apart

theorem strip {a : Strips (Finset ι)} (hX : Named V D E (2*s) s n X) (hi : X ⊆ I O)
    (hn : n ≤ 10) (hc : a.gap W) (hl : Layers V D E (2*s) s a) :
    paid a X (Signal.mix c₀ f) B₀ := by
  intro j
  exact h.four he hp hx d o t ((hX.level hl j).more (by omega)) ((hX.below hl j).more (by omega))
    ((hX.level hl (j+1)).more (by omega))
    (a.cut j hc (ok := (· ⊆ I O)) (fun h₁ h₂ => h₂.trans h₁) hi)

theorem paid (hX : Named V D E (2*s) s 6 X) (hi : X ⊆ I O)
    (hg : ∀ i j, (J).separated i j → W i j) (hl : Lines V D E (2*s) s J) :
    Paid J X (Signal.mix c₀ f) B₀ := by
  exact ⟨h.strip he hp hx d o t hX hi (by decide) (gap_x J hg) hl.x,
    fun e => h.strip he hp hx d o t (hX.banded hl.x e) ((band_subset ..).trans hi)
      (by decide) (gap_y J hg) hl.y,
    fun e e' => h.strip he hp hx d o t ((hX.banded hl.x e).banded hl.y e')
      (((band_subset ..).trans (band_subset ..)).trans hi) (by decide) (gap_z J hg) hl.z⟩

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
