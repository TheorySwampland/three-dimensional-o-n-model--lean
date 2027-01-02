module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First-mesh data for one terminal belt. Uniformity requires
only the two support sets and the outer radius, so the states in
a signed test need not themselves be magnetic. -/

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

structure State (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H)
    (B : VonNeumannAlgebra H) (κ s w A : ℝ) (O : Set ℂ) (p : ℂ)
    (K : Finset (ℂ × ℝ)) : Prop where
  net : Seamless M
  unit : ‖Ω‖ = 1
  fixed : U Ω = Ω
  acts : ∀ E, conjugate U (M E) = M E
  invariant : conjugate U B = B
  ratio : κ ∈ Ioo (1:ℝ) 2
  positive : 0 < s
  lower : s ≤ w
  upper : w ≤ 1
  center : ‖p‖ ≤ 1
  location : closure O ⊆ closedBall p w
  inside : M (closure O) ≤ B
  room : ∀ z ∈ closure O, M (ball z (100*s)) ≤ B
  support : Edge K (Cell.envelope κ)
  spaced : Spaced K s
  count : K.card ≤ 9
  bounds : ∀ i ∈ K, ‖i.1‖ ≤ 1 ∧ i.2 ≤ 20
  price : ∃ ε, s < ε ∧ Uniform M Ω ε A
  nonneg : 0 ≤ A

namespace State

variable (h : State M Ω U B κ s w A O p K)
include h

theorem original (he : Edge K E) : Original V E K :=
  ⟨fun _ hi => lt_of_lt_of_le (pow_pos h.positive _) (h.spaced.1 _ hi),
    union_subset h.support he⟩

theorem amount : 0 ≤ amount₀ A w s := by
  have := h.nonneg
  unfold amount₀ Log.loss
  positivity

theorem assess [TopologicalSpace.SeparableSpace H] (he : Edge K E)
    (h₀ : Support V E (2*s) s 12 N) (h₁ : Support V E (2*s) s 12 S)
    (hN : IsOpen N) (hS : IsOpen S) (hT : IsOpen T) (hi : N ∪ S ∪ T ⊆ V)
    (ha : Disjoint N S) (hb : Disjoint N T)
    (hd : ∀ z ∈ S, ∀ y ∈ T, 3*s/8 ≤ dist z y)
    (hl : N ∪ S ∪ T ⊆ closure O)
    (c₀ : Bool → ℝ) (hp : ∀ i, Quarter.Pairs u v (x₀ i) (z₀ i) 1)
    (hx : ∀ i, ‖x₀ i‖ = 1) :
    |∑ i, c₀ i * Section.charge M (x₀ i) Ω N S T| ≤
      rate (amount₀ A w s) * ‖Signal.total c₀ z₀‖ := by
  have h₂ := (subset_union_left.trans subset_union_left).trans hi
  have h₃ := (subset_union_right.trans subset_union_left).trans hi
  obtain ⟨L,hh,hd',hn,hs⟩ := supports h.ratio h.positive (h.lower.trans h.upper)
    (h.original he) h.spaced h.count h.bounds h₂ h₃ h₀ h₁
  have k : Shape L s N S T :=
    ⟨hN,hS,hT,isBounded_ball.subset h₂,isBounded_ball.subset h₃,
      isBounded_ball.subset (subset_union_right.trans hi),ha,hb,hn,hs,hd⟩
  obtain ⟨_,hε,hA⟩ := h.price
  have hs' : S ⊆ closure O := (subset_union_right.trans subset_union_left).trans hl
  have hg := hA ⟨h.positive,hε⟩ h.lower h.upper h.center hh hd' k (hs'.trans h.location)
    (fun _ hz => h.room _ (hs' hz))
  exact charge h.net k h.positive hl h.inside h.unit h.invariant h.fixed h.acts
    hg h.amount c₀ hp hx

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end
