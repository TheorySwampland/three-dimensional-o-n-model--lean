module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Finite
public import ONModel3D.StatisticalMechanics.Cylinder.Count.Uniform

/-! Uniform integer counts on each fixed shifted window follow from the positive-integer heat trace law, oscillator.md (1)–(2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Filter

theorem window {N : ℕ+} {β ρ D : ℝ} {lead : ℕ+ → ℝ}
    (hvac : ∀ L : ℕ+, Even L.val → 4 ≤ L.val → IsVacuumValue N L β (lead L))
    (hshift : ∃ A : ℝ, Uniformly N D (fun L _ _ c _ => shift ρ c L ≤ A))
    (hbound : ∃ M : ℝ, Uniformly N D (fun _ _ R _ p =>
      (∑' a : {a : Occupation // MatchesMomentum p a},
        (multiplicity R a.val : ℝ) * Real.exp (-frequency a.val)) ≤ M))
    (htrace : ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
      Uniformly N D (fun L _ R c p => TraceEstimate β ρ (lead L) c L R p r ε))
    {u v : ℝ} (_huv : u < v) (hu : u ∉ Set.range frequency) (hv : v ∉ Set.range frequency) :
    Uniformly N D (fun L _ R c p => WindowCount β ρ (lead L) c L R p u v) := by
  obtain ⟨A,hA⟩ := hshift
  obtain ⟨M,hM⟩ := hbound
  obtain ⟨K,η,hη,hK⟩ := finite_moments A M hu hv
  have hm := uniform_moments hA htrace K hη
  have ht := htrace 1 Nat.one_pos 1 zero_lt_one
  unfold Uniformly at hA hM hm ht ⊢
  filter_upwards [eventually_ge_atTop (⟨4,by decide⟩ : ℕ+),hA,hM,hm,ht]
    with L hL ha hb hh h he d R hR hr c hc p hp
  exact hK (hvac L he hL) (ha he d R hR hr c hc p hp) (hb he d R hR hr c hc p hp)
    (h he d R hR hr c hc p hp) (hh he d R hR hr c hc p hp)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
