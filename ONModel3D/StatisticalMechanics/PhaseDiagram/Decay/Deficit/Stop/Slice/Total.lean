module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Size

/-! Counting intervals and exceptional steps one order at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

variable {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {𝒯 : Test i j ν R L J A P I}

theorem card_protocol (step : ↥(slab s w R) × Fin m ≃ Fin K) :
    K = Fintype.card ↥(slab s w R) * m := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using (Fintype.card_congr step).symm

theorem edge_count (hc : Joint.Cover 𝒯 d e) :
    ((edge 𝒯).card:ℝ) ≤ ∑ r ∈ Icc L J, (r:ℝ)^d := by
  have h₁ : (∑ r ∈ Icc L J, (tests 𝒯 r).card) = Fintype.card I := by
    simp only [tests,card_filter]
    rw [sum_comm]
    simp [mem_Icc,𝒯.range]
  refine le_trans (Nat.cast_le.mpr (card_image_le.trans (card_univ.le))) ?_
  rw [← h₁,Nat.cast_sum]
  exact sum_le_sum fun r hr => hc.count r (mem_Icc.mp hr).1 (mem_Icc.mp hr).2

def power (A d : ℝ) := max d (3*A+12) + 2

theorem mesh_count (step : ↥(slab s w R) × Fin m ≃ Fin K)
    (hR : 0 < R) (hA : 0 ≤ A) (hJ : J = lastOrder A R) (hm : 2*J ≤ m)
    (hc : Joint.Cover 𝒯 d e) (hr : 2 ≤ r) (hr₁ : L ≤ r) (hr₂ : r ≤ J) :
    (Fintype.card (mesh 𝒯 m r).Index:ℝ) ≤ (r:ℝ)^(power A d) := by
  let M := mesh 𝒯 m r
  let U := extra P.site m J r
  let b := (tests 𝒯 r).image fun b => (𝒯.start b).val
  let a := (tests 𝒯 r).image fun b => (𝒯.stop b).val
  have h₁ : M.starts ⊆ b ∪ a ∪ U.starts := by
    intro l hl
    have h₁ := mem_filter.mp hl
    rcases mem_insert.mp h₁.1 with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_insert.mpr (Or.inl h),h₁.2⟩)
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_insert_of_mem h,h₁.2⟩)
  have h₂ : M.starts.card ≤ (tests 𝒯 r).card + (tests 𝒯 r).card + U.starts.card :=
    (card_le_card h₁).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have h₃ := cut_count P.site hR hA hJ hm (card_protocol step) hr
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  let g := max d (3*A+12)
  have h₄ := (hc.count r hr₁ hr₂).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ r) (show d ≤ g from le_max_left _ _))
  have h₅ := h₃.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ r)
    (show 3*A+12 ≤ g from le_max_right _ _))
  change (Fintype.card ↥M.starts : ℝ) ≤ _
  rw [Fintype.card_coe,power,Real.rpow_add (by positivity),Real.rpow_two]
  refine (Nat.cast_le.mpr h₂).trans ?_
  push_cast
  have h₆ : (3:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  exact (add_le_add (add_le_add h₄ h₄) h₅).trans (by
    change (r:ℝ)^g + (r:ℝ)^g + (r:ℝ)^g ≤ (r:ℝ)^g * (r:ℝ)^2
    linarith only [mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ (r:ℝ)^g)])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
