module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Single

/-! The readings of k ordinary chains together with one or two double windows. One window can sit on any of the k chains. Two windows sit on one chain or on two different chains, and in the second case their times are asymptotically independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} {U : Ultrafilter ι}
  {A : ι → Trial J} {a b : J}

omit [Fintype J] in
theorem part_zero (A : Trial J) {S : Finset J} (hS : S.Nonempty) (k : ℕ) :
    A.component S 0 k = 0 := by
  simp only [Trial.component,Marks.part,Marks.partE,Marks.active,ite_eq_right hS.ne_empty,
    Pi.zero_apply,ENNReal.zero_div,ENNReal.toReal_zero]

omit [Fintype J] in
theorem part_one (A : Trial J) {S : Finset J} (hS : S.Nonempty) :
    A.component S 1 0 = A.moment 1 S := by
  have h := Marks.moment_choose A.graph A.ordinary A.unit A.double S 1
  have hc := hS.card_pos
  rw [← Finset.sum_subset (Finset.range_mono (show 2 ≤ S.card+1 by omega)) fun j _ hj => by
      have : 1 < j := by simpa using hj
      rw [Nat.choose_eq_zero_of_lt this,Nat.cast_zero,zero_mul],
    Finset.sum_range_succ,Finset.sum_range_one] at h
  have hz := part_zero A hS 1
  change A.moment 1 S = _ at h
  rw [h,show Marks.part A.graph A.w A.W S 0 (1-0) = 0 from hz]
  simp

omit [Fintype J] in
theorem pair_subsets (a b : J) :
    ({a,b} : Finset J).powerset.erase ∅ = {{a},{b},{a,b}} := by
  ext T
  simp only [Finset.mem_erase,Finset.mem_powerset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hs⟩
    by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact .inr (.inr (hs.antisymm (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha
          · rwa [Finset.mem_singleton.mp hx])))
      refine .inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,fun x hx => ?_⟩)
      rcases Finset.mem_insert.mp (hs hx) with hx' | hx'
      · exact hx'
      · exact (hb (Finset.mem_singleton.mp hx' ▸ hx)).elim
    refine .inr (.inl ?_)
    have hu : ∀ x ∈ T, x = b := fun x hx => by
      rcases Finset.mem_insert.mp (hs hx) with rfl | hx'
      · exact (ha hx).elim
      · exact Finset.mem_singleton.mp hx'
    obtain ⟨x,hx⟩ := Finset.ne_empty_iff_nonempty.mp h
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hu x hx ▸ hx,hu⟩
  rintro (rfl|rfl|rfl) <;> simp

omit [Fintype J] in
theorem single_free (hab : a ≠ b) : ({a} : Finset J) ∉ ({{b},{a,b}} : Finset (Finset J)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Finset.singleton_inj,hab,false_or]
  intro h
  exact hab (Finset.mem_singleton.mp (h ▸ show b ∈ ({a,b} : Finset J) by simp)).symm

omit [Fintype J] in
theorem second_free (hab : a ≠ b) : ({b} : Finset J) ∉ ({{a,b}} : Finset (Finset J)) := by
  simp only [Finset.mem_singleton]
  intro h
  exact hab (Finset.mem_singleton.mp (h ▸ show a ∈ ({a,b} : Finset J) by simp))

omit [Fintype J] in
theorem pair_left (hab : a ≠ b) : ({a,b} : Finset J) \ {a} = {b} := by
  ext x; simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · tauto
  rintro rfl; exact ⟨.inr rfl,hab.symm⟩

omit [Fintype J] in
theorem pair_right (hab : a ≠ b) : ({a,b} : Finset J) \ {b} = {a} := by
  rw [Finset.pair_comm]; exact pair_left hab.symm

theorem part_two (A : Trial J) (hab : a ≠ b) :
    A.component {a,b} 2 0 = (∫ r, A.product {a} r * A.joint 1 {b} r ∂A.law 1) +
      ∫ r, A.product {b} r * A.joint 1 {a} r ∂A.law 1 := by
  have hn (c d : J) : 0 ≤ ∫ r, A.product {c} r * A.joint 1 {d} r ∂A.law 1 :=
    Marks.integral_nonneg _ _ _ fun r hr hu => mul_nonneg (Marks.total_nonneg A.double _ hu)
      (Panel.mixed_nonneg _ A.ordinary _ A.double _ hr)
  have h₁ {S : Finset J} (hS : S.Nonempty) (F : Reading A.I) :
      Marks.active (mix A.graph A.w A.w) (Marks.coeff A.W) 1 S F =
        act (Marks.assigned (Marks.coeff A.W) S (mix A.graph A.w A.w)) F := by
    funext q
    rw [Marks.active]
    dsimp only
    rw [Finset.sum_eq_single_of_mem S (Finset.mem_erase.mpr
      ⟨hS.ne_empty,Finset.mem_powerset_self S⟩)]
    · rw [Finset.sdiff_self,Marks.active,ite_eq_left rfl]
    intro T hT hne
    have hu := Finset.mem_erase.mp hT
    have : S \ T ≠ ∅ := fun h => hne
      ((Finset.mem_powerset.mp hu.2).antisymm (Finset.sdiff_eq_empty_iff_subset.mp h))
    rw [Marks.active,ite_eq_right this]
    exact Marks.act_zero _ _
  have hs := pair_subsets (J := J) a b
  have hd₁ := pair_left hab
  have hd₂ := pair_right hab
  have he : Marks.partE A.graph A.w A.W {a,b} 2 0 =
      ENNReal.ofReal (∫ r, A.product {a} r * A.joint 1 {b} r ∂A.law 1) +
      ENNReal.ofReal (∫ r, A.product {b} r * A.joint 1 {a} r ∂A.law 1) := by
    rw [show ENNReal.ofReal (∫ r, A.product {a} r * A.joint 1 {b} r ∂A.law 1) = _ from
        two_chains A.graph A.ordinary A.double a b,
      show ENNReal.ofReal (∫ r, A.product {b} r * A.joint 1 {a} r ∂A.law 1) = _ from
        two_chains A.graph A.ordinary A.double b a,← ENNReal.add_div]
    unfold Marks.partE
    congr 1
    rw [Marks.active]
    dsimp only
    rw [hs,Finset.sum_insert (single_free hab),Finset.sum_insert (second_free hab),Finset.sum_singleton,
      hd₁,hd₂,Finset.sdiff_self,h₁ (Finset.singleton_nonempty b),h₁ (Finset.singleton_nonempty a),
      show Marks.active (mix A.graph A.w A.w) (Marks.coeff A.W) 1 ∅
        (iterate (mix A.graph A.w A.w) 0 (Z A.graph)) = 0 from
          Marks.active_zero _ _ (by simp) _]
    rw [show act (Marks.assigned (Marks.coeff A.W) {a,b} (mix A.graph A.w A.w)) 0 1 = 0 from
      Marks.act_zero _ _,add_zero]
    rfl
  rw [Trial.component,Marks.part,he,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hn a b),ENNReal.toReal_ofReal (hn b a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
