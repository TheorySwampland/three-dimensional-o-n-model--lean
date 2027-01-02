module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Cancel
import Mathlib.Tactic.Linarith

/-! All labels are retained by the joint chart. Restriction to
the common disk produces a genuine finite row for the measured
tree, with exactly the same labels. -/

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

structure Marked (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ s : ℝ) (D : ι → Set ℂ)
    (k N : ℕ) (p q u t : ℝ) (i o : Bool → ℝ) : Prop extends Display M Ω κ s D where
  marks : ∀ z, Resolves (envelope κ) D (label k N p q u t i o z)

theorem marked [TopologicalSpace.SeparableSpace H]
    (m : Input M Ω) (h : Roots M κ p q u δ i o R)
    (g : Mesh.Setting M k N p q u t (1/16)) (r : Fence.Layout k N p q u t κ)
    (hs : 0 < s) (hb : 24*s ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ),
      Marked M Ω κ s D k N p q u t i o := by
  classical
  obtain ⟨ι,f,d,D,a,b⟩ := display m r.ratio hs hb (listing h g r)
  exact ⟨ι,f,d,D,a,b⟩

namespace Marked

variable (w : Marked M Ω κ s D k N p q u t i o)
include w

theorem outer : Resolves A₀ D V₀ := w.marks (.inl ())

theorem node (hn : n ≤ N) (hj : j < count k n) (a b : Bool) :
    Resolves A₀ D (Exact.piece k p q n j a b t) :=
  w.marks (.inr (.inl (Mesh.key k hn hj a b)))

theorem clipped (g : Mesh.Setting M k N p q u t (1/16))
    (hn : n ≤ N) (hj : j < count k n) (a b : Bool) :
    Resolves V₀ W (Exact.piece k p q n j a b t) :=
  Subchart.resolves w.outer (w.node hn hj a b) (g.listing.inside (Mesh.key k hn hj a b))

theorem roots (b : Bool) :
    Resolves A₀ D (ball 0 (i b)) ∧ Resolves A₀ D (ball 0 (rad p q b)) ∧
      Resolves A₀ D (ball 0 (o b)) :=
  ⟨w.marks (.inr (.inr (.inl b))),w.marks (.inr (.inr (.inr (.inl b)))),
    w.marks (.inr (.inr (.inr (.inr (.inl b)))))⟩

theorem last (hj : j < count k N) : Resolves A₀ D O :=
  w.marks (.inr (.inr (.inr (.inr (.inr ⟨j,hj⟩)))))

theorem row [TopologicalSpace.SeparableSpace H]
    (m : Input M Ω) (g : Mesh.Setting M k N p q u t (1/16))
    (hs : s ≤ u/8) (hw : s ≤ Fan.width k N) :
    ∃ f, Mesh.Row M Ω k N p q u t s W f := by
  obtain ⟨h₁,h₂⟩ := cut w.toDisplay w.outer (Circles.ball 0 g.radius)
  refine g.row m h₁ ?_ w.step hs hw h₂
  intro n hn j hj
  have hh := w.clipped g hn hj false false
  change Resolves V₀ W (Fan.parent (Fan.window k (Exact.multiplier t)) n j ∩
    Fan.region p q (Fan.angle k n j + 0)) at hh
  rw [add_zero] at hh
  exact ⟨hh,w.clipped g hn hj true true⟩

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
