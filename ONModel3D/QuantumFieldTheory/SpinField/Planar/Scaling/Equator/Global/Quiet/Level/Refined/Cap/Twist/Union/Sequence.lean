module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Leaf
import Mathlib.Tactic.Linarith

/-! Choose one genuine physical table for each admissible mesh.
The two components of every last increment remain available
separately for their local projected estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union

open Set Metric
open Refined.Cell (envelope Resolves tile)
open Refined.Transverse (Circles)
open Refined.Refinement (Extends joined combined)
open Twist.Mesh (Input Listing)
open Twist.Subchart (Display clip)

variable {ι η : Type} [DecidableEq ι] [Fintype ι] [DecidableEq η] [Fintype η]
    {D : ι → Set ℂ} {L : η → Set ℂ} {V E : Set ℂ}
    {κ s p q u t a : ℝ} {k N n j m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {i o δ R : Bool → ℝ}

local notation "A₀" => envelope κ
local notation "V₀" => Exact.outer q u t

open Fence (hood enlarged)
open Twist.Fan (angle)
open Refined.Dyadic (step)
variable {b : Bool}

local notation "E₀" => ball (0:ℂ) (rad p q b)
local notation "I₀" => ball (0:ℂ) (i b)
local notation "O₀" => ball (0:ℂ) (o b)
local notation "E₁" => Exact.piece k p q N j true b t
local notation "O" => hood k N q u t j
local notation "A" => enlarged k N q u t j
local notation "W" => clip V₀ D
local notation "s₀" => step a n

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Loop.Time Filter

variable {G : Ground H} {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {K : Submodule ℂ H} {U : Motion H} {d : ℝ}

local notation "M₀" => planeNet G.net
local notation "g₀" => Dome.Chart M₀ k N p q u t (1/16) Fence.span i

variable [TopologicalSpace.SeparableSpace H] {F : ℕ → Book.Index k N → H → ℝ}
    {Y : ℕ → ℕ → Bool → H → ℝ} {C : ℝ}

def Measured (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ s : ℝ)
    (k N : ℕ) (p q u t : ℝ) (i o : Bool → ℝ)
    (F : Book.Index k N → H → ℝ) (Y : ℕ → Bool → H → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ),
    Marked M Ω κ s D k N p q u t i o ∧
    F = Layer.terms M Ω κ s D k N p q t i o (hood k N q u t) ∧
    Y = Layer.leafFee M Ω κ s D k N p q t (hood k N q u t)

theorem sequence (m₀ : Input M Ω) (h : Roots M κ p q u δ i o R)
    (g : Mesh.Setting M k N p q u t (1/16)) (r : Fence.Prepared k N p q u t κ a m) :
    ∃ (F : ℕ → Book.Index k N → H → ℝ) (Y : ℕ → ℕ → Bool → H → ℝ),
      ∀ n ≥ m, Measured M Ω κ (step a n) k N p q u t i o (F n) (Y n) := by
  classical
  let β := (Book.Index k N → H → ℝ) × (ℕ → Bool → H → ℝ)
  let P (n : ℕ) (z : β) := Measured M Ω κ (step a n) k N p q u t i o z.1 z.2
  have hh (n : ℕ) (hn : m ≤ n) : ∃ z : β, P n z := by
    obtain ⟨ι,h₁,h₂,D,w⟩ := marked m₀ h g r.toLayout (Dyadic.pos r.positive_time n)
      (by linarith only [r.fine hn,r.basis.narrow])
    exact ⟨(Layer.terms M Ω κ (step a n) D k N p q t i o (hood k N q u t),
      Layer.leafFee M Ω κ (step a n) D k N p q t (hood k N q u t)),ι,h₁,h₂,D,w,rfl,rfl⟩
  let z (n : ℕ) := Classical.epsilon (P n)
  exact ⟨fun n => (z n).1,fun n => (z n).2,
    fun _ hn => Classical.epsilon_spec (hh _ hn)⟩

theorem terminal (m₀ : Lower.Source G τ V₁) (hd : Cell.Dilates G) (g : g₀)
    (r : Fence.Prepared k N p q u t κ a m)
    (p₀ : Input M₀ G.vacuum) (f : Reservoir.Charts M₀ G.vacuum U K d)
    (h : ∀ n ≥ m, Measured M₀ G.vacuum κ (step a n) k N p q u t i o (F n) (Y n))
    (hj : j < count k N) (b : Bool) (hc : 0 ≤ C)
    (hr : Band.Budget (M₀ O) G.vacuum (M₀ O).commutant (M₀ (Exact.piece k p q N j true b t)) C) :
    Samples M₀ G.vacuum κ a m (Exact.piece k p q N j true b t) O A (fun n => Y n j b) := by
  refine samples p₀ f r hc hr ?_
  intro n hn
  obtain ⟨ι,h₁,h₂,D,w,_,hy⟩ := h n hn
  exact ⟨ι,h₁,h₂,D,w.terminal m₀ hd g r.toLayout (r.budget hn) hj b,by rw [hy]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
