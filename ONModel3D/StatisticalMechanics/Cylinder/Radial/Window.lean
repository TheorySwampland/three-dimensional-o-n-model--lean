module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Control
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Tail
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Range

/-! The conditional sign estimate and the variance estimate in the
same total field window. The constants are independent of both the
width and the choice of field in the window. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open Filter
open Cylinder.Sign (period Space)
open Cylinder.Resistance (wide le_wide)

def TailOn (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] (cap : ℕ+ → ℝ) : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ L in Shape.widths,
    ∀ H ∈ Set.Icc (C * Real.log L.val) (cap L),
    let p := period r L
    let h := H / Fintype.card (Space r L)
    Conditional.Tail (Ghost.law N β p h) (Sign.action β p h) K

def ControlOn (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] (cap : ℕ+ → ℝ) : Prop :=
  ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ᶠ L in Shape.widths,
    ∀ H ∈ Set.Icc (C * Real.log L.val) (cap L),
      spread N β (period r L) H ≤ (V / L.val)^2

variable {N : ℕ+} {β : ℝ} {r : ℕ} [NeZero r]

theorem TailOn.narrow (h : TailOn N β r wide) : Tail N β r := by
  obtain ⟨C,K,hC,hK,he⟩ := h
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [he] with L hL H hH
  exact hL H ⟨hH.1,hH.2.trans (le_wide L)⟩

theorem ControlOn.narrow (h : ControlOn N β r wide) : Control N β r := by
  obtain ⟨C,V,hC,hV,he⟩ := h
  refine ⟨C,V,hC,hV,?_⟩
  filter_upwards [he] with L hL H hH
  exact hL H ⟨hH.1,hH.2.trans (le_wide L)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
