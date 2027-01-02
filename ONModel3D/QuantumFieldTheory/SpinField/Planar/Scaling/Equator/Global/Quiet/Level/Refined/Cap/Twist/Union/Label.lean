module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Pair
import Mathlib.Tactic.Linarith

/-! The full finite catalogue. Every geometry in it is contained
in the common chart. The larger radial grid also resolves this
chart itself. -/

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

def rad (p q : ℝ) (b : Bool) := if b then q else p

structure Roots (M : Set ℂ → VonNeumannAlgebra H) (κ p q u : ℝ) (δ i o R : Bool → ℝ) : Prop where
  pair : ∀ b, Pair M κ 0 (rad p q b) (δ b) (i b) (o b)
  small : ∀ b, o b ≤ rad p q b + u/1024
  room : ∀ b, o b < R b

open Fence (hood)

abbrev Key (k N : ℕ) := Unit ⊕ Mesh.Key k N ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Fin (count k N)

def label (k N : ℕ) (p q u t : ℝ) (i o : Bool → ℝ) : Key k N → Set ℂ :=
  Sum.elim (fun _ => Exact.outer q u t) (Sum.elim (Mesh.family k N p q t)
    (Sum.elim (fun b => ball 0 (i b)) (Sum.elim (fun b => ball 0 (rad p q b))
      (Sum.elim (fun b => ball 0 (o b)) (fun j => hood k N q u t j.val)))))

theorem rad_mem (h : Fan.Strip p q u) (b : Bool) : rad p q b ∈ Ioc (0:ℝ) q := by
  cases b
  · exact ⟨h.core,h.order⟩
  exact ⟨h.core.trans_le h.order,le_rfl⟩

theorem outer_lt (h : Roots M κ p q u δ i o R) (g : Mesh.Setting M k N p q u t a)
    (b : Bool) : o b < Exact.chart q u t := by
  have ht := (Exact.room ⟨g.strip.positive,g.strip.narrow⟩ g.choice.index
    (g.strip.core.trans_le g.strip.order) g.gap).1
  linarith only [ht,(rad_mem g.strip b).2,h.small b,g.strip.positive]

theorem listing (h : Roots M κ p q u δ i o R) (g : Mesh.Setting M k N p q u t (1/16))
    (r : Fence.Layout k N p q u t κ) :
    Listing A₀ (label k N p q u t i o) := by
  have hv : V₀ ⊆ A₀ := ball_subset_ball (by
    linarith only [g.margin.2,g.strip.positive,Cell.chart_large r.ratio])
  have h₁ (b : Bool) := h.pair b
  have hl (z : Key k N) :
      let X := label k N p q u t i o z
      IsOpen X ∧ X ⊆ V₀ ∧ Circles (frontier X) := by
    rcases z with (_|x|b|b|b|j)
    · exact ⟨isOpen_ball,Subset.rfl,Circles.ball _ g.radius⟩
    · exact ⟨g.listing.opened _,g.listing.inside _,g.listing.circles _⟩
    · exact ⟨isOpen_ball,ball_subset_ball
        (((h₁ b).cuts.lower.trans (h₁ b).cuts.upper).trans (outer_lt h g b)).le,
        Circles.ball 0 (h₁ b).cuts.pos⟩
    · exact ⟨isOpen_ball,ball_subset_ball ((rad_mem g.strip b).2.trans g.margin.1.le),
        Circles.ball 0 (rad_mem g.strip b).1⟩
    · exact ⟨isOpen_ball,ball_subset_ball (outer_lt h g b).le,
        Circles.ball 0 ((h₁ b).target.positive.trans (h₁ b).cuts.upper)⟩
    exact ⟨isOpen_ball,r.outer j.val,Circles.ball _ r.base_pos⟩
  exact ⟨fun z => (hl z).1,fun z => (hl z).2.1.trans hv,fun z => (hl z).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
