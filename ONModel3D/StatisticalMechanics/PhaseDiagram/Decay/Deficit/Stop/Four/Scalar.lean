module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Reply
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Tail

/-! The order-four scalar reading of one is the joint fourth cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Table.Partition Table.Partition.Series
open Report (Record)
open scoped Classical

theorem corrected_four (M : Series (Fin 4) ℝ) (h : M ∅ = 1) :
    corrected (fun B => #B ≤ 3) M M univ = loga M univ := by
  let H := -cut (fun B => #B ≤ 3) (loga M) + loga M
  have he : corrected (fun B => #B ≤ 3) M M = expo H := by
    rw [corrected,show H = _ from rfl,expo_add,expo_loga_unit h]
  let B := (univ : Finset (Fin 4)).erase 0
  have h₀ : (0 : Fin 4) ∉ B := notMem_erase _ _
  have hb : insert 0 B = univ := insert_erase (mem_univ _)
  have hc : #B = 3 := by simp [B,card_erase_of_mem]
  rw [he,← hb,expo_insert H h₀,Series.mul_apply,sum_eq_single_of_mem B (mem_powerset_self B)]
  · rw [show B \ B = ∅ by simp,expo_empty,mul_one,slot_apply H h₀,hb]
    simp [H,cut]
  · intro A hA hn
    have hAB := mem_powerset.mp hA
    have hs : #A < #B := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB,hn⟩)
    have ha : (0 : Fin 4) ∉ A := fun h => h₀ (hAB h)
    have ht : #(insert 0 A) ≤ 3 := by rw [card_insert_of_notMem ha]; omega
    rw [slot_apply H ha]
    simp [H,cut,ht]

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
  {T : Walk μ K} {k : ℕ} {ξ : Record K} {Q : V → Ω → ℝ}

theorem single_four (hQ : ∀ x, Walk.Tame μ (Q x)) (h : T.mass k ξ ≠ 0) (x : Fin 4 → V) :
    T.single Q (fun _ => 1) k ξ ⟨4,x⟩ = Low.cumulantAt T Q k ξ x := by
  rw [← T.single_univ k ξ hQ (Walk.Tame.const 1)]
  exact corrected_four (Walk.moments (T.mean k ξ) (fun _ => 1) fun i => Q (x i))
    ((Walk.moments_empty _ _ _).trans (Walk.mean_one h))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
