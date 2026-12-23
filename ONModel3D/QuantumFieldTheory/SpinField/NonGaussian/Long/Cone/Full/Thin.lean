module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Spread

/-! Weights between zero and one with small total mass carry a small part of the row. They are cut at a small level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Bridge.Prediction Threshold State
open Harmonic (Limit.Joint)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {v : ℕ → ℕ} {B M : ℕ}

theorem thin (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hB : Shrink ν B) (hM : B*16 ≤ M)
    (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ S : Arrival, S.Ready M (v i) →
      ∀ W : ↥S.box → ℝ, (∀ x, 0 ≤ W x) → (∀ x, W x ≤ 1) → (∀ x, W x ≠ 0 → x ∈ S.panel (v i)) →
        ∑ x, W x ≤ ρ * ((2:ℝ)^(v i))^3 →
          ∑ x, W x * response S.graph S.q S.a x ≤ ε * S.row (v i) := by
  obtain ⟨ρ,hρ,hs⟩ := sparse h hη hB hM (half_pos hε)
  refine ⟨ε/2*ρ,by positivity,hs.mono fun i hi S hS W h₀ h₁ hW hw => ?_⟩
  classical
  let T := (S.panel (v i)).filter fun x => ε/2 ≤ W x
  have hc : (T.card:ℝ) ≤ ρ * ((2:ℝ)^(v i))^3 := by
    have ht : (T.card:ℝ) * (ε/2) ≤ ∑ x, W x := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum T W (ε/2) fun x hx => (Finset.mem_filter.mp hx).2).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => h₀ x
    refine le_of_mul_le_mul_right ((ht.trans hw).trans_eq ?_) (half_pos hε)
    ring
  have ht := hi S hS T (Finset.filter_subset _ _) hc
  have hn (x : ↥S.box) : 0 ≤ response S.graph S.q S.a x := response_nonneg ..
  have he : ∑ x, W x * response S.graph S.q S.a x =
      ∑ x ∈ S.panel (v i), W x * response S.graph S.q S.a x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [show W x = 0 from by by_contra hh; exact hx (hW x hh),zero_mul]
  rw [he,← Finset.sum_filter_add_sum_filter_not (S.panel (v i)) fun x => ε/2 ≤ W x]
  have h₂ : ∑ x ∈ T, W x * response S.graph S.q S.a x ≤ ε/2 * S.row (v i) :=
    (Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hn x) (h₁ x)).trans ht
  have h₃ : ∑ x ∈ (S.panel (v i)).filter (fun x => ¬ε/2 ≤ W x), W x * response S.graph S.q S.a x ≤
      ε/2 * S.row (v i) := by
    rw [Arrival.row,Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
      (not_le.mp (Finset.mem_filter.mp hx).2).le (hn x)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
      mul_nonneg (half_pos hε).le (hn x)
  change ∑ x ∈ T, _ + _ ≤ _
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
