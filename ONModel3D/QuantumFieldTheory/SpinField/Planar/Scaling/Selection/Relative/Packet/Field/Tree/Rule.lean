module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Support
import Mathlib.Tactic.Linarith

/-! Erase the unused offsets from the large cube. Extending a reading
by a fixed letter is harmless because only the filtered sites enter
the terminal rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference Meet MeasureTheory Filter Stress Critical
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extent grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} {a Δ : ℝ}

variable [Nonempty A]

theorem compressed (hc : Mixing.Interior K) (hm : Margin K a) (t : ℕ) :
    let r := extent m t
    ∃ J : Channel (width r) A, ∃ hi : Mixing.Interior J,
      (∀ i ∈ J.cell, ‖i‖ + 1/2 ≤ (width r:ℝ)*a) ∧ Margin J a ∧
        Terminal.rule hi = Tree.power (Terminal.rule hc) t := by
  intro r
  let C := (box r).filter fun i => ‖i‖ + 1/2 ≤ (width r:ℝ)*a
  let back (w : ↥C → A) (x : ↥(box r)) :=
    if hx : x.val ∈ C then w ⟨x.val,hx⟩ else Classical.arbitrary A
  let J : Channel (width r) A := ⟨C,fun w => Tree.power (Terminal.rule hc) t 0 (back w)⟩
  have hi : Mixing.Interior J := by
    intro i hi k
    have hf := (Finset.mem_filter.mp hi).1
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff] at hf
    have hu := hf k
    have hb : |i k| ≤ (r:ℤ) := abs_le.mpr hu
    unfold width
    push_cast
    omega
  have hs (i) (hi : i ∈ J.cell) : ‖i‖ + 1/2 ≤ (width r:ℝ)*a :=
    (Finset.mem_filter.mp hi).2
  refine ⟨J,hi,hs,fun x y he => congrArg J.rule (funext fun d => he d (hs _ d.property)),?_⟩
  funext i w
  refine Eq.trans ?_ (power_constant hc t 0 i w)
  apply power_margin hc hm
  intro d hd
  have hb : d.val ∈ C := Finset.mem_filter.mpr ⟨d.property,hd⟩
  simp only [back,dite_eq_left hb,Function.comp_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
