module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Graph

/-! A uniform square-integral bound pays for a single variable,
including a possible incoming edge. The same estimate applies to
all points already fixed outside the remaining set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Function

variable {n : ℕ} {μ : Measure (Point 2)} {C : ℝ≥0∞}
    {f : Fin n → Fin n} {s : Finset (Fin n)} {i : Fin n}

namespace Prices

theorem exists_vertex (f : Fin n → Fin n) (hs : s.Nonempty) :
    ∃ i ∈ s, (incoming s f i).card ≤ 1 := by
  obtain ⟨i, hi, h⟩ := Finset.exists_card_fiber_le_of_card_le_mul
    (s := s) (f := f) hs (by rw [mul_one] : s.card ≤ s.card * 1)
  exact ⟨i, hi, (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i s))).trans h⟩

variable (P : Prices μ C) (x : Config 2 n)

theorem outgoing (f : Fin n → Fin n) (i : Fin n) :
    Measurable (fun y => P.edge f (update x i y) i) ∧
      (∫⁻ y, (P.edge f (update x i y) i)^2 ∂μ) ≤ C := by
  by_cases he : f i = i
  · simp only [edge, ite_eq_left he, update_self]
    exact ⟨P.measurable_one, P.square_one⟩
  simp only [edge, ite_eq_right he, update_self, update_of_ne he, P.symmetric _ (x (f i))]
  exact ⟨P.measurable_pair.comp (measurable_const.prodMk measurable_id), P.square_pair _⟩

theorem back_bound (hi : (incoming s f i).card ≤ 1) :
    Measurable (P.back s f i x) ∧ (∫⁻ y, (P.back s f i x y)^2 ∂μ) ≤ C := by
  have hm : Measurable (P.back s f i x) :=
    Finset.measurable_prod _ fun j _ =>
      P.measurable_pair.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hi) with h|h
  · simp only [back, Finset.card_eq_zero.mp h, Finset.prod_empty]
    exact (lintegral_mono (fun y => pow_le_pow_left' (P.one_ge y) 2)).trans P.square_one
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  simp only [back, hj, Finset.prod_singleton]
  exact P.square_pair _

private theorem square_sum (a b : ℝ≥0∞) : a * b ≤ a^2 + b^2 := by
  rw [sq, sq]
  rcases le_total a b with h|h
  · exact (mul_le_mul_left h b).trans le_add_self
  exact (mul_le_mul_right h a).trans le_self_add

theorem remove_bound (hi : i ∈ s) (hb : (incoming s f i).card ≤ 1) :
    (∫⁻ y, P.graph s f (update x i y) ∂μ) ≤
      (C + C) * P.graph (s.erase i) (remove f i) x := by
  obtain ⟨ha, h₁⟩ := P.outgoing x f i
  obtain ⟨hc, h₂⟩ := P.back_bound x hb
  refine (lintegral_mono (P.graph_update s f x hi)).trans ?_
  rw [lintegral_mul_const _ (show Measurable (fun y => P.edge f (update x i y) i * P.back s f i x y)
    from ha.mul hc)]
  refine mul_le_mul_left ?_ _
  refine (lintegral_mono (fun y => square_sum (P.edge f (update x i y) i) (P.back s f i x y))).trans ?_
  rw [lintegral_add_left (show Measurable (fun y => (P.edge f (update x i y) i)^2)
    from ha.pow_const _)]
  exact add_le_add h₁ h₂

end Prices


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
