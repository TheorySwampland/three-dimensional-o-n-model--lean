module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Merge
import Mathlib.Tactic.Linarith

/-! The nontrivial case bounds the logarithmic cost of the complete arrangement by the cardinality of the selected paths. If the cost is larger, boundedness already suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory Real
open Frontier (Bounded reading moment total bounded_reading)
open scoped Classical

variable {Ω I T : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : I → Bundle Ω} {s : Finset I} {q δ e : ℝ}

theorem rate_lt {t P : ℝ} (ht : 0 < t) {n : ℕ}
    (h : exp e * (t^(-P))^n < 1) :
    e < P * log t * n := by
  rw [Real.rpow_def_of_pos ht,← exp_natCast_mul,← exp_add,exp_lt_one_iff] at h
  linarith only [h]

theorem cover_card {V : I → Finset T} {L : Type} {A : Finset L} {C t P : ℝ}
    (ht : 0 < t) (hc : 0 < C) (ha : (A.card:ℝ) ≤ C * e)
    (hv : ∀ i ∈ s, C * (P * log t) ≤ (V i).card)
    (hh : exp e * (t^(-P))^s.card < 1) :
    A.card ≤ ∑ i ∈ s, (V i).card := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  refine (ha.trans (mul_le_mul_of_nonneg_left (rate_lt ht hh).le hc.le)).trans ?_
  rw [← mul_assoc,mul_comm _ (s.card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hv

theorem width_sharing {V : I → Finset T} {L : Type} {A D : Finset L}
    {U : I → Finset L} {w : ℕ} (hw : 1 ≤ w)
    (hm : A ⊆ D ∪ s.biUnion U) (hd : D.card ≤ ∑ i ∈ s, (V i).card)
    (ha : ∀ i ∈ s, (U i).card ≤ w * (V i).card) :
    A.card ≤ 2*w*(∑ i ∈ s, (V i).card) := by
  refine (card_le_card hm).trans ((card_union_le _ _).trans ?_)
  have hh := card_biUnion_le.trans (sum_le_sum ha)
  rw [← Finset.mul_sum] at hh
  have ht := hd.trans (Nat.le_mul_of_pos_left _ hw)
  rw [two_mul,add_mul]
  exact Nat.add_le_add ht hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
