module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Actual
public import ONModel3D.StatisticalMechanics.Cylinder.Count.Gap
public import ONModel3D.StatisticalMechanics.Cylinder.Count.Control

/-! For fixed window endpoints, a finite set of normalized moment inequalities determines the exact multiplicity simultaneously for every action, width and momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

theorem finite_moments (A M : ℝ) (hu : u ∉ Set.range frequency) (hv : v ∉ Set.range frequency) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ {N d L : ℕ+} {β ρ lead c : ℝ} {R : Action N d} {p : Option Momentum},
        IsVacuumValue N L β lead → shift ρ c L ≤ A →
        (∑' i, (model R p).weight i) ≤ M →
        TraceEstimate β ρ lead c L R p 1 1 →
        (∀ k ≤ K, |(actual β ρ lead c L R p).moment k - (model R p).moment k| ≤ η) →
        WindowCount β ρ lead c L R p u v := by
  obtain ⟨δ,hδ,hd,hgap⟩ := gap hu hv
  obtain ⟨K,η,hη,h⟩ := determine (Real.exp (max 0 A))
    (add_pos_of_nonneg_of_pos (abs_nonneg M) zero_lt_one)
    (Real.exp_pos (-v)) hδ hd (Real.exp (-u))
  refine ⟨K,min η 1,lt_min hη zero_lt_one,?_⟩
  intro N d L β ρ lead c R p h₀ hA hM hT hm
  obtain ⟨hs,ht⟩ := control h₀ hA hM hT ((hm 0 (Nat.zero_le K)).trans (min_le_right _ _))
  obtain ⟨hf,hn⟩ := actual_counts hT u v
  obtain ⟨l,hl⟩ := model_nat_sum R p u v
  have he := h hs ht hn (model_counts hl) (fun i => hgap i.val)
    (fun k hk => (hm k hk).trans (min_le_left _ _))
  refine ⟨hf, ?_⟩
  exact he.symm ▸ hl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
