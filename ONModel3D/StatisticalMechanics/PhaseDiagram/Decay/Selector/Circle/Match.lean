module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ring

/-! Sums over perfect matchings, nullcone/diagram.md. The recursive sum of
`Pairing.pairSum` may be expanded at any element, and it is the sum over the
involutions whose moved points are exactly the given set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_step pairSum_empty
  erase_pair_ssubset)

variable {ι : Type} [LinearOrder ι] {W : ι → ι → ℝ}

/-- The sum over matchings expanded at any of its elements. -/
theorem pairSum_expand (hW : ∀ i j, W i j = W j i) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    pairSum W s = ∑ j ∈ s.erase i, W i j * pairSum W ((s.erase i).erase j) := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    have hs : s.Nonempty := ⟨i, hi⟩
    set m := s.min' hs with hm
    have hms : m ∈ s := s.min'_mem hs
    by_cases him : i = m
    · rw [him]
      exact pairSum_step W hms (s.min'_le)
    have hme : m ∈ s.erase i := mem_erase.mpr ⟨Ne.symm him, hms⟩
    have hie : i ∈ s.erase m := mem_erase.mpr ⟨him, hi⟩
    have hsets : (s.erase m).erase i = (s.erase i).erase m := erase_right_comm
    have h1 (j : ι) (hj : j ∈ (s.erase m).erase i) :
        pairSum W ((s.erase m).erase j) =
          ∑ k ∈ ((s.erase m).erase i).erase j, W i k *
            pairSum W ((((s.erase m).erase i).erase j).erase k) := by
      have hij : i ≠ j := fun h => (mem_erase.mp hj).1 h.symm
      rw [ih _ (erase_pair_ssubset hms j) (mem_erase.mpr ⟨hij, hie⟩), erase_right_comm]
    have h2 (k : ι) (hk : k ∈ (s.erase i).erase m) :
        pairSum W ((s.erase i).erase k) =
          ∑ j ∈ ((s.erase m).erase i).erase k, W m j *
            pairSum W ((((s.erase m).erase i).erase j).erase k) := by
      have hmk : m ≠ k := fun h => (mem_erase.mp hk).1 h.symm
      rw [pairSum_step W (mem_erase.mpr ⟨hmk, hme⟩) fun l hl =>
        s.min'_le l (mem_of_mem_erase (mem_of_mem_erase hl)), erase_right_comm, hsets]
      exact sum_congr rfl fun j _ => by rw [erase_right_comm (a := k)]
    rw [pairSum_step W hms (s.min'_le), ← add_sum_erase _ _ hie, ← add_sum_erase _ _ hme,
      hsets, hW m i]
    refine congrArg _ ?_
    rw [← hsets]
    have hL : ∑ j ∈ (s.erase m).erase i, W m j * pairSum W ((s.erase m).erase j) =
        ∑ j ∈ (s.erase m).erase i, ∑ k ∈ ((s.erase m).erase i).erase j,
          W m j * (W i k * pairSum W ((((s.erase m).erase i).erase j).erase k)) :=
      sum_congr rfl fun j hj => by rw [h1 j hj, mul_sum]
    have hR : ∑ k ∈ (s.erase m).erase i, W i k * pairSum W ((s.erase i).erase k) =
        ∑ k ∈ (s.erase m).erase i, ∑ j ∈ ((s.erase m).erase i).erase k,
          W i k * (W m j * pairSum W ((((s.erase m).erase i).erase j).erase k)) :=
      sum_congr rfl fun k hk => by rw [h2 k (hsets ▸ hk), mul_sum]
    rw [hL, hR]
    refine (sum_comm' (t' := (s.erase m).erase i) (s' := fun k => ((s.erase m).erase i).erase k)
      (by intro j k; simp only [mem_erase]; tauto)).trans ?_
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

section Involution

variable [Fintype ι]

/-- The perfect matchings of `s`: involutions which move exactly the points of `s`. -/
def matchings (s : Finset ι) : Finset (Equiv.Perm ι) :=
  univ.filter fun σ => (∀ i, σ (σ i) = i) ∧ ∀ i, σ i ≠ i ↔ i ∈ s

/-- The product of the kernel over the edges of a matching. -/
def edgeProd {R : Type*} [CommMonoid R] (W : ι → ι → R) (σ : Equiv.Perm ι) : R :=
  ∏ i with i < σ i, W i (σ i)

theorem mem_matchings {s : Finset ι} {σ : Equiv.Perm ι} :
    σ ∈ matchings s ↔ (∀ i, σ (σ i) = i) ∧ ∀ i, σ i ≠ i ↔ i ∈ s := by
  simp [matchings]

omit [Fintype ι] in
/-- Joining two fixed points of an involution. -/
theorem swap_mul {m j : ι} {τ : Equiv.Perm ι} (hm : τ m = m) (hj : τ j = j) :
    (Equiv.swap m j * τ) m = j ∧ (Equiv.swap m j * τ) j = m ∧
      ∀ k, k ≠ m → k ≠ j → (Equiv.swap m j * τ) k = τ k := by
  refine ⟨by simp [hm], by simp [hj], fun k h1 h2 => ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => h1 (τ.injective (h.trans hm.symm))
  · exact fun h => h2 (τ.injective (h.trans hj.symm))

theorem swap_mem {s : Finset ι} {m j : ι} (hm : m ∈ s) (hj : j ∈ s.erase m) {τ : Equiv.Perm ι}
    (hτ : τ ∈ matchings ((s.erase m).erase j)) : Equiv.swap m j * τ ∈ matchings s := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hτ
  have hjm := ne_of_mem_erase hj
  have fm : τ m = m := by simpa using (h2 m).not.mpr (by simp)
  have fj : τ j = j := by simpa using (h2 j).not.mpr (by simp)
  obtain ⟨e1, e2, e3⟩ := swap_mul fm fj
  have hk (k) (h : k ≠ m) (h' : k ≠ j) : τ k ≠ m ∧ τ k ≠ j :=
    ⟨fun e => h (τ.injective (e.trans fm.symm)), fun e => h' (τ.injective (e.trans fj.symm))⟩
  refine mem_matchings.mpr ⟨fun k => ?_, fun k => ?_⟩
  · by_cases h : k = m
    · rw [h, e1, e2]
    by_cases h' : k = j
    · rw [h', e2, e1]
    rw [e3 k h h', e3 _ (hk k h h').1 (hk k h h').2, h1]
  · by_cases h : k = m
    · rw [h, e1]
      exact ⟨fun _ => hm, fun _ => hjm⟩
    by_cases h' : k = j
    · rw [h', e2]
      exact ⟨fun _ => mem_of_mem_erase hj, fun _ => hjm.symm⟩
    rw [e3 k h h', h2]
    simp [h, h']

theorem mem_swap {s : Finset ι} {m : ι} {σ : Equiv.Perm ι} (hσ : σ ∈ matchings s) :
    Equiv.swap m (σ m) * σ ∈ matchings ((s.erase m).erase (σ m)) := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
  have e (k) (h : k ≠ m) (h' : k ≠ σ m) : (Equiv.swap m (σ m) * σ) k = σ k := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => h' (by rw [← e, h1])
    · exact fun e => h (σ.injective e)
  have em : (Equiv.swap m (σ m) * σ) m = m := by simp
  have ej : (Equiv.swap m (σ m) * σ) (σ m) = σ m := by simp [h1]
  refine mem_matchings.mpr ⟨fun k => ?_, fun k => ?_⟩
  · by_cases h : k = m
    · rw [h, em, em]
    by_cases h' : k = σ m
    · rw [h', ej, ej]
    rw [e k h h', e _ (fun e => h' (by rw [← e, h1])) (fun e => h (σ.injective e)), h1]
  · by_cases h : k = m
    · simp [h, em]
    by_cases h' : k = σ m
    · rw [h', ej]
      simp
    rw [e k h h', h2]
    simp [h, h']

theorem edgeProd_swap {R : Type*} [CommMonoid R] (W : ι → ι → R) {m j : ι} (hmj : m < j) {τ : Equiv.Perm ι} (hm : τ m = m)
    (hj : τ j = j) : edgeProd W (Equiv.swap m j * τ) = W m j * edgeProd W τ := by
  obtain ⟨e1, e2, e3⟩ := swap_mul hm hj
  have hs : univ.filter (fun i => i < (Equiv.swap m j * τ) i) =
      insert m (univ.filter fun i => i < τ i) := by
    ext k
    rw [mem_insert, mem_filter, mem_filter]
    by_cases h : k = m
    · simp [h, hm, hmj]
    by_cases h' : k = j
    · subst h'
      simp [hj, h, hmj.le]
    rw [e3 k h h']
    simp [h]
  rw [edgeProd, hs, prod_insert (by simp [hm]), e1, edgeProd]
  refine congrArg _ (prod_congr rfl fun k hk => ?_)
  have hk := (mem_filter.mp hk).2
  rw [e3 k (fun h => by subst h; exact hk.ne hm.symm) fun h => by subst h; exact hk.ne hj.symm]

theorem matchings_empty : matchings (∅ : Finset ι) = {1} := by
  ext σ
  simp only [mem_matchings, notMem_empty, iff_false, not_not, mem_singleton]
  exact ⟨fun h => Equiv.ext h.2, fun h => by simp [h]⟩

/-- A sum over perfect matchings by the partner of one element. -/
theorem sum_matchings {R : Type*} [AddCommMonoid R] {s : Finset ι} {m : ι} (hm : m ∈ s)
    (f : Equiv.Perm ι → R) : ∑ σ ∈ matchings s, f σ =
      ∑ j ∈ s.erase m, ∑ τ ∈ matchings ((s.erase m).erase j), f (Equiv.swap m j * τ) := by
  have hmaps : ∀ σ ∈ matchings s, σ m ∈ s.erase m := fun σ hσ => by
    obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
    have h3 := (h2 m).mpr hm
    exact mem_erase.mpr ⟨h3, (h2 _).mp fun h => h3 (σ.injective h)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j hj => ?_
  refine sum_nbij' (fun σ => Equiv.swap m j * σ) (fun τ => Equiv.swap m j * τ) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨h1, h2⟩ := mem_filter.mp hσ
    have h3 := mem_swap (m := m) h1
    rwa [h2] at h3
  · intro τ hτ
    have fm : τ m = m := by simpa using ((mem_matchings.mp hτ).2 m).not.mpr (by simp)
    exact mem_filter.mpr ⟨swap_mem hm hj hτ, by simp [fm]⟩
  · intro σ _
    simp [← mul_assoc]
  · intro τ _
    simp [← mul_assoc]
  · intro σ _
    simp [← mul_assoc]

/-- The recursive sum is the sum over all perfect matchings. -/
theorem pairSum_eq_matchings (W : ι → ι → ℝ) (s : Finset ι) :
    pairSum W s = ∑ σ ∈ matchings s, edgeProd W σ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have h : matchings (∅ : Finset ι) = {1} := by
        ext σ
        simp only [mem_matchings, notMem_empty, iff_false, not_not, mem_singleton]
        exact ⟨fun h => Equiv.ext h.2, fun h => by simp [h]⟩
      simp [h, edgeProd]
    set m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    have hmaps : ∀ σ ∈ matchings s, σ m ∈ s.erase m := fun σ hσ => by
      obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
      have h3 := (h2 m).mpr hm
      exact mem_erase.mpr ⟨h3, (h2 _).mp fun h => h3 (σ.injective h)⟩
    rw [pairSum_step W hm (s.min'_le), ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun j hj => ?_
    rw [ih _ (erase_pair_ssubset hm j), mul_sum]
    refine sum_nbij' (fun τ => Equiv.swap m j * τ) (fun σ => Equiv.swap m j * σ) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      have fm : τ m = m := by simpa using ((mem_matchings.mp hτ).2 m).not.mpr (by simp)
      exact mem_filter.mpr ⟨swap_mem hm hj hτ, by simp [fm]⟩
    · intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.mp hσ
      have h3 := mem_swap (m := m) h1
      rwa [h2] at h3
    · intro τ _
      simp [← mul_assoc]
    · intro σ _
      simp [← mul_assoc]
    · intro τ hτ
      have h := (mem_matchings.mp hτ).2
      have fm : τ m = m := by simpa using (h m).not.mpr (by simp)
      have fj : τ j = j := by simpa using (h j).not.mpr (by simp)
      have hlt : m < j := lt_of_le_of_ne (s.min'_le j (mem_of_mem_erase hj))
        (ne_of_mem_erase hj).symm
      exact (edgeProd_swap W hlt fm fj).symm

end Involution

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
