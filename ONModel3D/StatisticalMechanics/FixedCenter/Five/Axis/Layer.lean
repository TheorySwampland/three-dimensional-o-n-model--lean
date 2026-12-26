module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Angle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power

/-! The conditional angle graph has two copies of the horizontal edges, and
one vertical edge per vertex. All edge strengths are nonnegative throughout
the quarter-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang PhaseDiagram Real
open LayerBridge.Capacity (exchange)
open Moderate.Coupling (inner_share mix)
open Moderate.Exchange (edgeTable)
open Split (x)
open scoped unitInterval

variable {V E : Type}

namespace Model

variable (G : Model V E)

/-- Horizontal edges in either copy and the vertical edges. -/
def character : E ⊕ E ⊕ V → XY.Charge (V ⊕ V) :=
  Sum.elim (fun e => XY.evaluation (.inl (G.u e)) / XY.evaluation (.inl (G.v e)))
    (Sum.elim (fun e => XY.evaluation (.inr (G.u e)) / XY.evaluation (.inr (G.v e))) rung)

def strength (t : ℝ) (q : V → I) : E ⊕ E ⊕ V → ℝ :=
  Sum.elim (fun e => edgeTable G.u G.v G.J (x G.d q) (.inl e))
    (Sum.elim (fun e => edgeTable G.u G.v G.J (G.d - x G.d q) (.inl e))
      (fun i => G.s * (2 * cos t * sin t * amplitude G.d q i)))

theorem strength_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 (π / 2)) (q : V → I)
    (e : E ⊕ E ⊕ V) : 0 ≤ G.strength t q e := by
  rcases e with e | e | i
  · exact Moderate.Exchange.edgeTable_nonneg (u := G.u) (v := G.v) G.hJ (x G.d q) (.inl e)
  · exact Moderate.Exchange.edgeTable_nonneg (u := G.u) (v := G.v) G.hJ (G.d - x G.d q) (.inl e)
  · have hc := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ht.1, ht.2⟩
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
    exact mul_nonneg G.hs (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc) hs)
      (amplitude_nonneg _ _ _))

/-- The angle-dependent action within a single layer. -/
def layer [Fintype E] (w : V → ℝ) (z : V → Circle) : ℝ :=
  ∑ e : E, edgeTable G.u G.v G.J w (.inl e) * XY.re (z (G.u e) / z (G.v e))

def vertical [Fintype V] (t : ℝ) (q : V → I) (z : V ⊕ V → Circle) : ℝ :=
  ∑ i, G.s * (2 * cos t * sin t * amplitude G.d q i) * XY.re (rung i z)

/-- The part of the field independent of the angles. -/
def diagonal [Fintype V] (t : ℝ) (q : V → I) : ℝ :=
  G.s * ∑ i, (cos t ^ 2 * x G.d q i + sin t ^ 2 * (G.d - x G.d q) i)

theorem exchange_fill [Fintype E] (q : V → I) (z : V ⊕ V → Circle) :
    exchange G.u G.v G.bond (fill q z) =
      G.layer (x G.d q) (z ∘ Sum.inl) + G.layer (G.d - x G.d q) (z ∘ Sum.inr) := by
  rw [exchange, layer, layer, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [bond, fill, mix, inner_share axes, outer_diag, both_eq_one, one_mul, zero_add,
    edgeTable, Sum.elim_inl, Function.comp_apply, sqrt_first G.hd.1, sqrt_second G.hd.1]
  ring

theorem exp_layer [Fintype V] [Fintype E] (w : V → ℝ) (z : V → Circle) :
    exp (G.layer w z) =
      XY.angleWeight (Large.Plane.charge G.u G.v) (edgeTable G.u G.v G.J w) 1 z := by
  simp only [layer, XY.angleWeight, Fintype.sum_sum_type, Large.Plane.charge_edge, Pi.one_apply,
    mul_one, edgeTable, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero]

variable [Fintype V] [Fintype E]

theorem angleWeight_eq (t : ℝ) (q : V → I) (z : V ⊕ V → Circle) :
    XY.angleWeight G.character (G.strength t q) 1 z =
      exp (G.layer (x G.d q) (z ∘ Sum.inl) +
        (G.layer (G.d - x G.d q) (z ∘ Sum.inr) + G.vertical t q z)) := by
  simp only [XY.angleWeight, Fintype.sum_sum_type, Pi.one_apply, mul_one, strength, character,
    Sum.elim_inl, Sum.elim_inr, layer, vertical]
  rfl

omit [Fintype E] in
theorem field_fill (t : ℝ) (q : V → I) (z : V ⊕ V → Circle) :
    G.s * ∑ i, left G.d (swing (-t) (fill q z)) i = G.diagonal t q + G.vertical t q z := by
  rw [diagonal, vertical, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [left_swing, cos_neg, sin_neg, left_fill, right_fill, cross_fill G.hd.1]
  ring

theorem weight_fill (t : ℝ) (q : V → I) (z : V ⊕ V → Circle) :
    exp (G.action t (fill q z)) =
      exp (G.diagonal t q) * XY.angleWeight G.character (G.strength t q) 1 z := by
  rw [action, G.exchange_fill, G.field_fill, G.angleWeight_eq, ← exp_add]
  exact congrArg exp (by ring)

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
