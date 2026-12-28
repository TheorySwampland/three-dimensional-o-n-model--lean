module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Pressure
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Result
import Mathlib.Tactic

/-! The positive field decouples every fixed multiple and all three cube doublings.
The tail assumption is only needed on the short periodic slabs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

variable {j : Fin N} {t : ℕ+ → ℝ}

theorem FieldTail.shape (ht : FieldTail j β (fun L => Shape.field L ρ m (t L)))
    (hj : j ≠ 0) (hβ : 0 ≤ β) (r : ℕ) [NeZero r] :
    Shape.High N β ρ m r t := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  filter_upwards [Shape.even, ht.small hj hβ (show 0 < ε / (r+1:ℝ) by positivity)]
    with L hL hI
  rw [Real.dist_eq, sub_zero]
  refine (scaled_le N hβ hL ρ m (t L) r).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left (hI L L (.inl rfl) (.inl rfl)) hr.le).trans_lt (by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [hε])

theorem FieldTail.excess (ht : FieldTail j β (fun L => Shape.field L ρ m (t L)))
    (hj : j ≠ 0) (hβ : 0 ≤ β) :
    Excess.High N β ρ m t := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Shape.even, ht.small hj hβ (show 0 < ε / 16 by positivity)] with L hL hI
  rw [Real.dist_eq, sub_zero]
  refine (gap_le N hβ hL ρ m (t L)).trans_lt ?_
  have h₁ := hI L L (.inl rfl) (.inl rfl)
  have h₂ := hI (2*L) L (.inr rfl) (.inl rfl)
  have h₃ := hI (2*L) (2*L) (.inr rfl) (.inr rfl)
  linarith only [h₁,h₂,h₃,hε]

theorem shape (hβ : 0 ≤ β) (h : Tail N β ρ m δ) (r : ℕ) [NeZero r] {c : ℝ} (hc : 0 < c) :
    Shape.High N β ρ m r (fun L => c * Excess.upper δ L) := by
  obtain ⟨j, hj, ht⟩ := h
  exact (ht c hc).shape hj hβ r

theorem excess (hβ : 0 ≤ β) (h : Tail N β ρ m δ) {c : ℝ} (hc : 0 < c) :
    Excess.High N β ρ m (fun L => c * Excess.upper δ L) := by
  obtain ⟨j, hj, ht⟩ := h
  exact (ht c hc).excess hj hβ

theorem input (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/4)
    (he : Shape.Estimate N β ρ m 1 (Excess.lower δ) (Excess.upper δ))
    (h : Tail N β ρ m δ) : Skew.Input N β (Excess.bulk N β) := by
  refine Excess.input hβ hρ hm hδ hd he ?_ ?_
  · simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      excess hβ h (by norm_num : (0:ℝ) < 1/4)
  · simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      excess hβ h (by norm_num : (0:ℝ) < 1/2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
