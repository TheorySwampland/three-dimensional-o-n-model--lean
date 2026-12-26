module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Matching

/-! The partial matching sum with optional auxiliary vertices. Auxiliary vertices have
a common direction, hence no two of them can be paired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {ι : Type} [LinearOrder ι] {S A : Finset ι} {u : ι} {W : ι → ι → ℝ}

/-- Signed Wick value with the additional optional vertices weighted by `t = z / d`. -/
def auxiliary (W : ι → ι → ℝ) (t : ℝ) (A S : Finset ι) : ℝ :=
  ∑ T ∈ A.powerset, (-t) ^ T.card * paired W (S ∪ T)

theorem auxiliary_empty (hW : ∀ a b, W a b = W b a) (hA : ∀ a ∈ A, ∀ b ∈ A, W a b = 0)
    (t : ℝ) : auxiliary W t A ∅ = 1 := by
  rw [auxiliary, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  intro T hT hne
  obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hne
  have h0 : paired W T = 0 := by
    have he := paired_insert hW (notMem_erase a T)
    rw [insert_erase ha] at he
    rw [he, sum_eq_zero (fun b hb => ?_), neg_zero]
    rw [hA a (mem_powerset.mp hT ha) b (mem_powerset.mp hT (mem_of_mem_erase hb)), zero_mul]
  rw [empty_union, h0, mul_zero]

theorem auxiliary_insert (hW : ∀ a b, W a b = W b a) (hd : Disjoint S A)
    (hu : u ∉ S) (hv : u ∉ A) (t : ℝ) :
    auxiliary W t A (insert u S) =
      (∑ b ∈ A, t * W u b * auxiliary W t (A.erase b) S) -
        ∑ a ∈ S, W u a * auxiliary W t A (S.erase a) := by
  let B (T : Finset ι) (b : ι) := -((-t) ^ T.card * (W u b * paired W (S ∪ T.erase b)))
  let C (T : Finset ι) (a : ι) := (-t) ^ T.card * (W u a * paired W (S.erase a ∪ T))
  have he (T : Finset ι) (hT : T ∈ A.powerset) :
      (-t) ^ T.card * paired W (insert u S ∪ T) = (∑ b ∈ T, B T b) - ∑ a ∈ S, C T a := by
    have h1 := mem_powerset.mp hT
    have h2 : Disjoint S T := hd.mono_right h1
    have h3 : u ∉ S ∪ T := fun h => (mem_union.mp h).elim hu fun h' => hv (h1 h')
    rw [insert_union, paired_insert hW h3, sum_union h2, mul_neg, mul_add, mul_sum, mul_sum]
    have hs (a) (ha : a ∈ S) : (S ∪ T).erase a = S.erase a ∪ T := by
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp h2 ha)]
    have ht (b) (hb : b ∈ T) : (S ∪ T).erase b = S ∪ T.erase b := by
      rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp h2 hb)]
    have h4 : (∑ a ∈ S, (-t) ^ T.card * (W u a * paired W ((S ∪ T).erase a))) =
        ∑ a ∈ S, C T a := sum_congr rfl fun a ha => by rw [hs _ ha]
    have h5 : (∑ b ∈ T, (-t) ^ T.card * (W u b * paired W ((S ∪ T).erase b))) =
        -(∑ b ∈ T, B T b) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun b hb => by rw [ht _ hb]; simp [B]
    rw [h4, h5]
    ring
  rw [auxiliary, sum_congr rfl he, sum_sub_distrib, sum_powerset_member, sum_comm
    (s := A.powerset) (t := S)]
  refine congrArg₂ (· - ·) (sum_congr rfl fun b _ => ?_) (sum_congr rfl fun a _ => ?_)
  · rw [auxiliary, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hb : b ∉ T := fun h => notMem_erase _ _ (mem_powerset.mp hT h)
    unfold B
    rw [card_insert_of_notMem hb, pow_succ, erase_insert hb]
    ring
  · rw [auxiliary, mul_sum]
    exact sum_congr rfl fun T _ => by unfold C; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
