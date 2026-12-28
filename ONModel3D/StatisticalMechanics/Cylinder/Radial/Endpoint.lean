module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Error
import Mathlib.Tactic

/-! Both radial endpoints from the variance bound and the longitudinal estimate on the common field window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open scoped Topology
open FixedCenter.Large (prismMap)
open Shape (widths width_pos)
open Excess (lower)
open PhaseDiagram (torusMean)

variable {N L : ℕ+} {β ρ m δ C V d : ℝ} {r : ℕ} [NeZero r]

theorem Bias.zero (h : Bias N β ρ m δ r) (hδ : 0 < δ) (A : ℝ) :
    Tendsto (fun L => (L.val : ℝ) * lower δ L *
      (A / L.val + offset N L β ρ m δ r)) widths (𝓝 0) := by
  have he := ((Excess.lower_small hδ).const_mul A).add h.tendsto.abs
  rw [mul_zero, abs_zero, add_zero] at he
  refine he.congr fun L => ?_
  rw [offset, abs_mul, abs_of_pos (mul_pos (width_pos L) (Excess.lower_pos δ L)), mul_add]
  have := width_pos L
  field_simp

theorem Control.small (h : Control N β r) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hρ : 0 < ρ) (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1)
    (hb : Bias N β ρ (spontaneousMagnetization N β) δ r) :
    Shape.SmallEndpoint N β ρ (spontaneousMagnetization N β) r (lower δ) := by
  obtain ⟨A,-,hA⟩ := h.errors hN hβ hρ hm hδ hd hb
  have hp (L : ℕ+) := (mul_pos (width_pos L) (Excess.lower_pos δ L)).le
  constructor
  · exact squeeze_zero' (.of_forall fun L => mul_nonneg (hp L)
      (integral_nonneg fun _ => abs_nonneg _))
      (hA.mono fun L hL => mul_le_mul_of_nonneg_left hL.1 (hp L)) (hb.zero hδ A)
  · exact squeeze_zero' (.of_forall fun L => mul_nonneg (hp L)
      (integral_nonneg fun _ => abs_nonneg _))
      (hA.mono fun L hL => mul_le_mul_of_nonneg_left hL.2 (hp L)) (hb.zero hδ A)

theorem Control.endpoint (h : Control N β r) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hρ : 0 < ρ) (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1)
    (hb : Bias N β ρ (spontaneousMagnetization N β) δ r) {B : ℝ} (hB : 0 ≤ B)
    (hoff : ∀ᶠ L in widths, offset N L β ρ (spontaneousMagnetization N β) δ r ≤ B / L.val) :
    Shape.Endpoint N β ρ (spontaneousMagnetization N β) r (lower δ) := by
  obtain ⟨A,ha,hA⟩ := h.errors hN hβ hρ hm hδ hd hb
  refine ⟨A+B,add_pos_of_pos_of_nonneg ha hB,?_⟩
  filter_upwards [hA,hoff] with L hL hi
  rw [add_div]
  exact ⟨hL.1.trans (add_le_add le_rfl hi), hL.2.trans (add_le_add le_rfl hi)⟩

theorem pair (h : Control N β r) (h₁ : Control N β 1) (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hρ : 0 < ρ) (hm : 0 < spontaneousMagnetization N β) (hδ : 0 < δ) (hd : δ < 1)
    (D : Shape.Data N β ρ (spontaneousMagnetization N β) δ r) :
    Shape.SmallEndpoint N β ρ (spontaneousMagnetization N β) r (lower δ) ∧
    Shape.SmallEndpoint N β ρ (spontaneousMagnetization N β) 1 (lower δ) :=
  ⟨h.small hN hβ hρ hm hδ hd (D.bias hN hβ hρ hm hδ hd),
   h₁.small hN hβ hρ hm hδ hd
     (D.unit.bias hρ hm (Shape.Span.standard hδ hd)
       (Shape.Anchor.cube hN hβ hρ hm hδ hd D.unit D.quarter D.half))⟩


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
