module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Coarse
import Mathlib.Tactic.Linarith

/-! Each of the four energy terms is supported by the same
nine circles. Use the number of occupied strips near the disk
center, independently of the full chart and its empty labels. -/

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

open Refined.Refinement (Extends live mem_live Ignores)
open Refined.Boundary (factor digits)
open Twist.Subchart (Frame)

namespace State

variable [TopologicalSpace.SeparableSpace H] (h : State M Ω U B κ s w A O p K)
    (hp : ∀ i, Quarter.Pairs u v (x₀ i) (z₀ i) 1)
    (hx : ∀ i, ‖x₀ i‖ = 1)
    (d : Frame M Ω κ s D E O B)
    (t : ∀ i, Restricted (algebra M (envelope κ) D) (x₀ i) Ω (wide κ s D)
      (index (envelope κ) D O) (f i))
    (hd : w + 4*s ≤ (n:ℝ)*s)
include h hp hx d t hd

theorem energy {F : Set ℂ} (he : Edge K F) (hf : Resolves V D F)
    (hi : F ⊆ O) :
    |(J).energy (Signal.mix c₀ f) (I F)| ≤ factor n * B₀ := by
  have hv : Extends M V D D id := ⟨d.chart,d.chart,fun _ => rfl⟩
  have hg := Boundary.position hv h.ratio h.positive d.fine
  rw [Terminal.unchanged] at hg
  have hl : Lines V D F (2*s) s J := by
    rw [← Terminal.unchanged]
    exact Section.radial_grid hv d.radial h.positive (.inr rfl)
  have hw : Named V D F (2*s) s 6 (I F) :=
    (Named.test d.chart.open_base hf (by simp : I F ∈
      ({I F,(I F)ᶜ,∅,Finset.univ} : Finset (Finset (Finset ι))))).more (by decide)
  have hh := h.paid (c₀ := c₀) he hp hx d.chart d.belt t hw (Cell.index_mono hi) d.gap hl
  refine hh.bound (c := digits s p) ?_ (mul_nonneg (rate_nonneg h.amount) (norm_nonneg _))
  intro i hi'
  exact near hg (mem_live.mpr ((Cell.mem_index.mp hi').mono inter_subset_left))
    (mem_closedBall.mp (h.location (subset_closure (hi (Cell.anchor_inside hf hi'))))) hd

theorem difference (he : Edge K E) (ho : Edge K O) (hi : E ⊆ O)
    (ht : ∀ i, Ignores (I O) (f i)) :
    |Valuation.edge ((J).energy (Signal.mix c₀ f)) (I E)| ≤ 4 * (factor n * B₀) := by
  have h₁ := h.energy (c₀ := c₀) hp hx d t hd he d.disk hi
  have h₂ := h.energy (c₀ := c₀) hp hx d t hd ho d.belt Subset.rfl
  have h₃ := h.energy (c₀ := c₀) hp hx d t hd
    (show Edge K (O \ closure E) from ho.inter he.outside) (d.belt.sdiff d.disk) sdiff_subset
  have hv : Resolves V D ∅ := ⟨isOpen_empty,empty_subset _,fun _ => .inr (by simp)⟩
  have h₄ := h.energy (c₀ := c₀) hp hx d t hd (by simp [Edge]) hv (empty_subset _)
  have hg : Ignores (I O \ ∅) (Signal.mix c₀ f) := by
    rw [Finset.sdiff_empty]
    exact Signal.support c₀ ht
  have hj := Cell.index_mono (A := V) (D := D) hi
  rw [Cell.index_sdiff d.disk] at h₃
  rw [Cell.index_empty] at h₄
  rw [Restricted.edge_eq_of hg _ (Finset.empty_subset _) hj,
    Finset.sdiff_empty,Valuation.four,Finset.empty_union,Finset.empty_union,
    Finset.union_sdiff_of_subset hj,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄]

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
