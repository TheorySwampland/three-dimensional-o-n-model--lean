module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Spacing
import Mathlib.Tactic.Linarith

/-! The measured four-corner identity on a common partition. Although
several distinct circular supports can meet a window, only its actual
two arms enter the charge and these are well separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric
open Refined.Cell (Resolves index algebra grid tile anchor)
open Refined.Reading (Inside ClosedPair onRegion join_indices)
open Refined.Parity (Tested Far)
open Refined.Valuation (Grid four)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {U V E F X : Set ℂ}
    {wide : Finset ι → Finset ι → Prop} {f : Finset (Finset ι) → ℝ}
    {p q u a w κ b : ℝ} {g : Grid (Finset ι)}

variable [TopologicalSpace.SeparableSpace H]

theorem measured (c : Cell.Chart M V D)
    (t : Tested (algebra M V D) x Ω wide f) (d : Resolves V D E) (e : Resolves V D F)
    (hc : ClosedPair M V E F) (h : Inside M V x Ω (E ∪ F))
    (hd : Far wide g (index V D (F \ closure E)) (index V D (E \ closure F))) :
    let y := onRegion M V D x Ω g f
    Section.charge M x Ω (E ∩ F) (F \ closure E) (E \ closure F) =
      y E + y F - y (E ∩ F) - y (E ∪ F) := by
  obtain ⟨h₁,h₂,h₃⟩ := join_indices d e
  have hu : Disjoint (E ∩ F) (F \ closure E) :=
    disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz.1)
  have hv : Disjoint (E ∩ F) (E \ closure F) :=
    disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz.2)
  have ha : Disjoint (F \ closure E) (E \ closure F) :=
    disjoint_left.mpr fun _ hz hz' => hz.2 (subset_closure hz'.1)
  have he := t.cross (Cell.index_disjoint (e.sdiff d) hu) (Cell.index_disjoint (d.sdiff e) hv)
    (Cell.index_disjoint (d.sdiff e) ha) ((d.inter e).exact c hc.common)
    (by rw [h₁]; exact e.exact c hc.right) (by rw [h₂]; exact d.exact c hc.left)
    (by rw [h₃]; exact (d.union e).exact c hc.whole)
    (by rw [h₃]; exact h.indexed c (d.union e)) hd
  rw [← Section.value c he (Section.mark (d.inter e)) (Section.mark (e.sdiff d))
    (Section.mark (d.sdiff e)),four,h₃,h₁,h₂,add_comm]
  rfl

local notation "E₀" => before p q a V
local notation "E₁" => after p q a w U

theorem Panel.charge (h : Panel p q u a w U V) (c : Cell.Chart M X D)
    (ht : Tested (algebra M X D) x Ω (Cell.apart (tile X D) (3*(b/8))) f)
    (hb : 0 < b) (hs : b ≤ w)
    (hf : Cell.Fine (Cell.tile X D) (b/8))
    (d : Resolves X D E₀) (e : Resolves X D E₁)
    (hc : ClosedPair M X E₀ E₁) (hi : Inside M X x Ω (ball 0 q)) :
    let y := onRegion M X D x Ω (grid (tile X D) b) f
    Section.charge M x Ω (E₀ ∩ E₁) (E₁ \ closure E₀) (E₀ \ closure E₁) =
      y (U ∩ region p q (a+w)) + y (V ∩ region p q a) -
        y (U ∩ region p q a) - y (V ∩ region p q (a+w)) := by
  have hg : Far (Cell.apart (tile X D) (3*(b/8))) (grid (tile X D) b)
      (index X D (E₁ \ closure E₀)) (index X D (E₀ \ closure E₁)) := by
    intro i hi j hj
    have hz := Cell.anchor_inside (e.sdiff d) hi
    have hy := Cell.anchor_inside (d.sdiff e) hj
    have h₁ : ‖anchor (tile X D) i‖ ≤ 6 := by
      linarith only [mem_ball_zero_iff.mp (h.bounded (.inr hz.1)),h.outside]
    have h₂ : ‖anchor (tile X D) j‖ ≤ 6 := by
      linarith only [mem_ball_zero_iff.mp (h.bounded (.inl hy.1)),h.outside]
    have hl := Cell.grid_separates hb h₁ h₂ (by linarith only [h.toCut.gap hz hy,hb,hs])
    exact ⟨Cell.grid_far hb (by linarith only [hb]) hf hl,hl⟩
  have he := measured c ht d e hc (hi.mono c.net ht.unit ht.base.vacuum.unit h.bounded) hg
  dsimp only at he ⊢
  rw [he,h.toCut.common,h.toCut.whole,add_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
