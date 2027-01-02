module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both endpoints of a terminal increment use the same physical
motion. Move each full real row, then add their projected prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Filter
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Refined.Dyadic (step)
open Twist.Fence (hood enlarged)
open Twist.Price (Projected Actual)
open Loop.Time

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {G : Ground H} {D : VonNeumannAlgebra H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {U : Motion H} {V : ℕ → ℕ → Motion H}
    {u κ t a d e ε A C : ℝ} {k N m n j : ℕ}
    {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {δ i o R : Bool → ℝ}
    {F : ℕ → Book.Index k N → H → ℝ} {Y : ℕ → ℕ → Bool → H → ℝ}

local notation "M" => planeNet G.net
local notation "p₀" => Fan.radius u 1
local notation "q₀" => Fan.radius u 2
local notation "g₀" => Dome.Chart M k N p₀ q₀ u t (1/16) Fence.span i
local notation "r₀" => Fence.Prepared k N p₀ q₀ u t κ a m
local notation "h₀" => Union.Roots M κ p₀ q₀ u δ i o R
local notation "B₀" => hood k N q₀ u t
local notation "L" => Log.loss u 30

def Preserves (K : Submodule ℂ H) (V : ℕ → ℕ → Motion H) (k N : ℕ) :=
  ∀ j < count k N, (∀ x ∈ K, V N j x ∈ K) ∧ ∀ x ∈ K, (V N j).symm x ∈ K

theorem leaf (f : Reservoir.Charts M G.vacuum U K e)
    (q : Reading D G.vacuum J l p)
    (h : Fence.Bound M G.vacuum K ε C) (r : r₀) (hu : u < ε)
    (hr : Nest.Reduces q.disk.1 q.disk.2 K)
    (hs : Preserves K V k N) (hv : ∀ j, V N j G.vacuum = G.vacuum)
    (hi : ∀ j, conjugate (V N j) (M (enlarged k N q₀ u t j)) ≤ D)
    (hw : ∀ j < count k N, ∀ b : Bool, Union.Samples M G.vacuum κ a m
      (Exact.piece k p₀ q₀ N j true b t) (B₀ j) (enlarged k N q₀ u t j) (fun n => Y n j b))
    (hn : m ≤ n)
    (w : Union.Measured M G.vacuum κ (step a n) k N p₀ q₀ u t i o (F n) (Y n))
    (hA : 2*C ≤ A) (j : Fin (count k N)) :
    Projected q.disk.1 q.disk.2 K (V N j.val) (F n (.inr (.inl j))) (A * L) := by
  obtain ⟨h₁,h₂⟩ := hs j.val j.isLt
  have hp (b : Bool) : Projected q.disk.1 q.disk.2 K (V N j.val) (Y n j.val b) (C * L) := by
    obtain ⟨u₀,v₀,X,hh⟩ := hw j.val j.isLt b
    exact h.move f r hu j.isLt hn b (fun _ hg => (hh _ hg).2) (hh _ hn).1
      hr (hv _) h₁ h₂ (hi _)
  rw [w.leaf]
  refine ((hp true).sub (hp false)).mono ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hA]) (by unfold Log.loss; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
