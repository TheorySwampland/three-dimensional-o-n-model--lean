module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Price
import Mathlib.Tactic.Linarith

/-! Include all prescribed labels in the same radial chart.
The first summand supplies the radial cuts and a diameter bound.
The second summand marks the physical window table. -/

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

theorem display [TopologicalSpace.SeparableSpace H] (m : Input M Ω)
    (hκ : κ ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (hb : 24*s ≤ 1)
    (h : Listing A₀ D) :
    ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (L : η → Set ℂ),
      Display M Ω κ s L ∧ ∀ i, Resolves A₀ L (D i) := by
  classical
  obtain ⟨K,hK⟩ := Reading.covers κ hs
  let P := Reading.overlay 0 κ s K
  let W := Sum.elim P D
  have hh := Reading.chart m.net 0 hκ hs K
  have g := joined hh (h.chart m.net isOpen_ball isBounded_ball)
  have e : Extends M A₀ P W Sum.inl := ⟨hh,g,fun _ => rfl⟩
  have hr := Section.radial hh hκ hs
  have ht := g.measured m.unit ⟨0,mem_ball_self (Cell.chart_pos hκ)⟩ m.cyclic
  exact ⟨_,inferInstance,inferInstance,W,
    ⟨g,hκ,hs,hb,fun c hc k => e.resolves (hr c hc k),
      combined (Reading.overlay_circles 0 hκ hs K) h.circles,
      e.finer (hK.fine 0 hκ),ht⟩,fun i => g.resolves (Sum.inr i)⟩

theorem cut (d : Display M Ω κ s D) (h : Resolves A₀ D V) (hc : Circles (frontier V)) :
    Listing V (clip V D) ∧ Cell.Fine (tile V (clip V D)) (s/8/4) :=
  ⟨Subchart.listing ⟨d.chart.opened,d.chart.inside,d.circles⟩ h.opened hc,
    Subchart.fine h d.tiles⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
