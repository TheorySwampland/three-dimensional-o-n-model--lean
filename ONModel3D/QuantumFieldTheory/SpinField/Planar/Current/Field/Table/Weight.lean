module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Layout

/-! Apply the weighted exchange recursion with no additional ordinary
labels. The exchange constants are chosen before the dipole length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Decay.Growth (Leg centre Weighted leg_weight)
open PhaseDiagram.Decay.Growth.Leg (fix aux)

variable {h g G B D L : ℝ} {r : ℕ} {m : ℕ} {p : Label m → Site}

def coefficient (n : ℕ) :=
  max 1 (max ((n:ℝ) * 4^(n-2)) (16 * (2^(n-3) * (n:ℝ))^4))

theorem Layout.weighted (s : Layout h r g G B D (max 1 L) p) (hh : 0 < h) (n : ℕ) :
    Weighted (balanced h p) (bond h p) (fun _ => D) (fun _ => factor (G/g) * B)
      (fun _ : Empty => 0) n (coefficient n) L := by
  have hL : 1 ≤ max 1 L := le_max_left ..
  have hK : 1 ≤ coefficient n := le_max_left ..
  have hf := zero_lt_one.trans_le (factor_one (div_pos s.row.large s.row.small))
  have hn := nonneg hh p
  refine ⟨fun i => ⟨s.positive hL i,s.cost,(mul_pos hf s.row.harmonic).le⟩,
    fun _ => le_rfl,hn,flip h p,empty h p,unbalanced h p,?_,?_,?_,
    ?_,?_,s.triple hh hL hK,s.mirror hh hL hK⟩
  · intro W Z P M P' M' hc _ a ha
    refine (multiple hh p n W Z P M P' M' a ha ?_).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (add_nonneg ?_ ?_))
    · simp only [Multiset.card_add] at hc
      omega
    all_goals
      refine Multiset.sum_nonneg fun t ht => ?_
      obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp ht
      exact mul_nonneg (hn _ _) (hn _ _)
  · intro i P M hc
    refine (pair hh p n P M (fix i) ?_).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) ?_)
    · simp only [Multiset.card_add,Multiset.card_cons] at hc
      omega
    refine Multiset.sum_nonneg fun t ht => ?_
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp ht
    refine Multiset.sum_nonneg fun t ht => ?_
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ht
    exact mul_nonneg (hn _ _) (hn _ _)
  · intro i
    exact placed_single hh p (fix i) (aux i)
  · intro a b hab
    rw [placed_single hh,unit_price,unit_price,← sq]
    exact s.upper a b hab
  · exact fun i => (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)).trans (s.dipole i)

private theorem initial (a b : Fin 4) (hab : a ≠ b) :
    (({a,b} : Finset (Fin 4)).val.map (fix (O := Empty)) +
      ({a,b} : Finset (Fin 4)).val.map fix + (∅ : Finset Empty).val.map PhaseDiagram.Decay.Growth.Leg.free) =
      ({fix a,fix a,fix b,fix b} : Multiset (Label 4)) := by
  rw [Finset.insert_val_of_notMem (by simpa using hab : a ∉ ({b} : Finset (Fin 4)))]
  simp only [Finset.singleton_val,Finset.empty_val,Multiset.map_add,Multiset.map_singleton,
    Multiset.map_zero,add_zero,Multiset.insert_eq_cons,← Multiset.singleton_add]
  rw [add_add_add_comm,add_assoc]


theorem weight_bound (m : ℕ) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ r : ℕ, ∀ g G B D : ℝ, ∀ p : Label m → Site,
      Layout h r g G B D L p → ∀ X Y : Finset (Fin m), Disjoint X Y → X.card + Y.card = m →
      balanced h p (X.val.map fix + X.val.map fix + (∅ : Finset Empty).val.map PhaseDiagram.Decay.Growth.Leg.free)
        (Y.val.map fix + Y.val.map fix + (∅ : Finset Empty).val.map PhaseDiagram.Decay.Growth.Leg.free) ≤
        C * (factor (G/g) * B)^m := by
  obtain ⟨n,hw⟩ := leg_weight.{0,0} m
  obtain ⟨L,C,_,hC,hb⟩ := hw (coefficient n)
  refine ⟨max 1 L,C,le_max_left ..,hC,fun h hh r g G B D p s X Y hX hc => ?_⟩
  have ht := hb (Fin m) Empty _ _ _ _ _ (s.weighted hh n) X Y ∅ ∅ hX
    (by simp) (by simp [hc])
  rw [Finset.empty_union,Finset.prod_empty,mul_one] at ht
  have h₁ (i : Fin m) : D ≤ Real.sqrt (bond h p i) :=
    Real.le_sqrt_of_sq_le (s.bound (le_max_left ..) i)
  have h₂ := mul_pos (zero_lt_one.trans_le (factor_one (div_pos s.row.large s.row.small)))
    s.row.harmonic
  have hv : (∏ i ∈ (X ∪ Y),
      factor (G/g) * B * D / Real.sqrt (bond h p i)) ≤ (factor (G/g) * B)^m := by
    refine (Finset.prod_le_prod₀ (g := fun _ => factor (G/g) * B) (fun i _ => div_nonneg (mul_pos h₂ s.cost).le
      (Real.sqrt_nonneg _)) (fun i _ => ?_)).trans_eq ?_
    · exact (div_le_iff₀ (Real.sqrt_pos.mpr (s.positive (le_max_left ..) i))).mpr
        (mul_le_mul_of_nonneg_left (h₁ i) h₂.le)
    · rw [Finset.prod_const,Finset.card_union_of_disjoint hX,hc]
  exact ht.trans (mul_le_mul_of_nonneg_left hv hC.le)

theorem four_bound :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ r : ℕ, ∀ g G B D : ℝ, ∀ p : Label 4 → Site,
      Layout h r g G B D L p →
      Trail.fourCharge h (p (fix 0)) (p (fix 1)) (p (fix 2)) (p (fix 3)) ≤
        C * (factor (G/g) * B)^4 := by
  obtain ⟨L,C,hL,hC,hb⟩ := weight_bound 4
  refine ⟨L,C,hL,hC,fun h hh r g G B D p s => ?_⟩
  have ht := hb h hh r g G B D p s {0,2} {1,3} (by decide) (by decide)
  rw [initial 0 2 (by decide),initial 1 3 (by decide)] at ht
  simpa [balanced,Trail.fourCharge] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
