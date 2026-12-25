module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Mover
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! The colour factor of a permutation is a product over its cycles, and a transposition
inserts an element into a cycle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Finset Equiv.Perm

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {S : Finset ι}
  {k l : ι} {σ τ : Equiv.Perm ι}

/-- The colours which are constant along `σ`, with the weights `χ`. -/
def tone (χ : ι → A → ℂ) (σ : Equiv.Perm ι) : ℂ :=
  ∑ a : ι → A, if ∀ v, a (σ v) = a v then ∏ v, χ v (a v) else 0

omit [DecidableEq ι] [Fintype A] [DecidableEq A] in
theorem cycle_const {a : ι → A} (h : ∀ v, a (σ v) = a v) {v w : ι} (hv : σ.SameCycle v w) :
    a w = a v := by
  obtain ⟨n, -, rfl⟩ := hv.exists_pow_eq'
  clear hv
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]

/-- The colour factor of a permutation without fixed points. -/
theorem tone_cycles (χ : ι → A → ℂ) (hσ : ∀ v, σ v ≠ v) :
    tone χ σ = ∏ c ∈ σ.cycleFactorsFinset, ∑ a, ∏ v ∈ c.support, χ v a := by
  have hc (v : ι) : σ.cycleOf v ∈ σ.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hσ v))
  let c (v : ι) : σ.cycleFactorsFinset := ⟨σ.cycleOf v, hc v⟩
  have hp (d : σ.cycleFactorsFinset) : ∃ v, c v = d := by
    obtain ⟨d, hd⟩ := d
    obtain ⟨v, hv⟩ := (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support
    exact ⟨v, Subtype.ext (cycle_is_cycleOf hv hd).symm⟩
  choose p hp using hp
  have hs (v w : ι) : c v = c w ↔ σ.SameCycle v w := by
    rw [Subtype.ext_iff]
    refine ⟨fun h => ?_, fun h => h.cycleOf_eq⟩
    have h1 : w ∈ (σ.cycleOf w).support := mem_support_cycleOf_iff.mpr
      ⟨SameCycle.refl σ w, mem_support.mpr (hσ w)⟩
    rw [show σ.cycleOf w = σ.cycleOf v from h.symm] at h1
    exact (mem_support_cycleOf_iff.mp h1).1
  have hf (d : σ.cycleFactorsFinset) : (univ.filter fun v => c v = d) = d.1.support := by
    ext v
    rw [mem_filter, and_iff_right (mem_univ v)]
    refine ⟨fun h => ?_, fun h => Subtype.ext (cycle_is_cycleOf h d.2).symm⟩
    rw [← h]
    exact mem_support_cycleOf_iff.mpr ⟨SameCycle.refl σ v, mem_support.mpr (hσ v)⟩
  rw [← prod_coe_sort, Fintype.prod_sum, tone, ← sum_filter]
  refine (sum_nbij' (fun b v => b (c v)) (fun a d => a (p d)) (fun b _ => ?_) (fun a _ => mem_univ _)
    (fun b _ => ?_) (fun a ha => ?_) fun b _ => ?_).symm
  · refine mem_filter.mpr ⟨mem_univ _, fun v => congrArg b ((hs _ _).mpr ?_)⟩
    exact (sameCycle_apply_left.mpr (SameCycle.refl σ v))
  · exact funext fun d => congrArg b (hp d)
  · exact funext fun v => cycle_const (mem_filter.mp ha).2 ((hs _ _).mp (hp (c v)).symm)
  · rw [← prod_fiberwise univ c]
    refine prod_congr rfl fun d _ => ?_
    rw [hf]
    refine prod_congr rfl fun v hv => ?_
    rw [← hf d] at hv
    exact congrArg (fun e => χ v (b e)) (mem_filter.mp hv).2.symm

/-- A fixed point gives the trace of its weight. -/
theorem tone_fixed (χ : ι → A → ℂ) (hk : σ k = k) (h0 : ∑ a, χ k a = 0) : tone χ σ = 0 := by
  rw [tone, ← (Equiv.funSplitAt k A).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_eq_zero fun b _ => ?_
  let e (a : A) : ι → A := (Equiv.funSplitAt k A).symm (a, b)
  have h1 (a : A) : e a k = a := by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h2 (a : A) {v : ι} (hv : v ≠ k) : e a v = b ⟨v, hv⟩ := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hv]
  have h3 (a a' : A) : (∀ v, e a (σ v) = e a v) → ∀ v, e a' (σ v) = e a' v := by
    intro h v
    by_cases hv : v = k
    · rw [hv, hk]
    · have h4 : σ v ≠ k := fun h' => hv (σ.injective (h'.trans hk.symm))
      rw [h2 a' h4, h2 a' hv, ← h2 a h4, ← h2 a hv]
      exact h v
  have h5 (a : A) : ∏ v, χ v (e a v) = χ k a * ∏ v ∈ univ.erase k, χ v
      (if hv : v ≠ k then b ⟨v, hv⟩ else a) := by
    rw [← mul_prod_erase univ _ (mem_univ k), h1]
    refine congrArg _ (prod_congr rfl fun v hv => ?_)
    rw [h2 a (ne_of_mem_erase hv), dite_eq_left (ne_of_mem_erase hv)]
  change ∑ a, (if ∀ v, e a (σ v) = e a v then ∏ v, χ v (e a v) else 0) = 0
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact Fintype.sum_empty _
  by_cases h : ∀ v, e a₀ (σ v) = e a₀ v
  · have h6 (a : A) : (if ∀ v, e a (σ v) = e a v then ∏ v, χ v (e a v) else 0) =
        χ k a * ∏ v ∈ univ.erase k, χ v (if hv : v ≠ k then b ⟨v, hv⟩ else a₀) := by
      rw [ite_eq_left (h3 a₀ a h), h5]
      refine congrArg _ (prod_congr rfl fun v hv => ?_)
      rw [dite_eq_left (ne_of_mem_erase hv), dite_eq_left (ne_of_mem_erase hv)]
    simp only [h6]
    rw [← sum_mul, h0, zero_mul]
  · exact sum_eq_zero fun a _ => ite_eq_right fun h' => h (h3 a a₀ h')

/-- Inserting an element into a cycle keeps the property of being one cycle. -/
theorem cycle_swap (hk : k ∉ S) (hl : l ∈ S) (hτ : τ ∈ movers S) :
    (Equiv.swap k l * τ).IsCycleOn (insert k S : Finset ι) ↔ τ.IsCycleOn (S : Finset ι) := by
  set ρ := Equiv.swap k l * τ with hρ
  have hτk : τ k = k := mem_movers.mp hτ k hk
  have h1 : ρ k = l := by simp [hρ, hτk]
  have h2 {v : ι} (hv : v ∈ S) (h : τ v = l) : ρ v = k := by simp [hρ, h]
  have h3 {v : ι} (hv : v ∈ S) (h : τ v ≠ l) : ρ v = τ v :=
    Equiv.swap_apply_of_ne_of_ne (fun h' => hk (h' ▸ mover_mem hτ hv)) h
  have hb {σ : Equiv.Perm ι} {S : Finset ι} (hσ : σ ∈ movers S) :
      Set.BijOn σ (S : Set ι) (S : Set ι) := by
    refine ⟨fun v hv => mover_mem hσ hv, σ.injective.injOn, fun v hv =>
      ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩⟩
    by_contra h
    have h4 := mem_movers.mp hσ _ h
    rw [Equiv.apply_symm_apply] at h4
    exact h (h4 ▸ hv)
  have hρm : ρ ∈ movers (insert k S) := mover_swap (mem_insert_of_mem hl) hτ
  constructor
  · intro h
    refine ⟨hb hτ, fun x hx y hy => ?_⟩
    obtain ⟨n, -, hn⟩ := (h.2 (mem_coe.mpr (mem_insert_of_mem hx))
      (mem_coe.mpr (mem_insert_of_mem hy))).exists_pow_eq'
    have h4 (n : ℕ) : (ρ ^ n) x ∈ insert k S ∧
        τ.SameCycle x (if (ρ ^ n) x = k then l else (ρ ^ n) x) := by
      induction n with
      | zero =>
        have h5 : x ≠ k := fun h' => hk (h' ▸ hx)
        refine ⟨mem_insert_of_mem hx, ?_⟩
        simp only [pow_zero, Equiv.Perm.one_apply, ite_eq_right h5]
        exact SameCycle.refl τ x
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        generalize (ρ ^ n) x = v at ih
        refine ⟨mover_mem hρm ih.1, ?_⟩
        have hlk : l ≠ k := fun h' => hk (h' ▸ hl)
        by_cases hv : v = k
        · rw [ite_eq_left hv] at ih
          rw [hv, h1, ite_eq_right hlk]
          exact ih.2
        · have hvS := (mem_insert.mp ih.1).resolve_left hv
          rw [ite_eq_right hv] at ih
          by_cases h6 : τ v = l
          · rw [h2 hvS h6, ite_eq_left rfl, ← h6]
            exact sameCycle_apply_right.mpr ih.2
          · have h7 : τ v ≠ k := fun h' => hk (h' ▸ mover_mem hτ hvS)
            rw [h3 hvS h6, ite_eq_right h7]
            exact sameCycle_apply_right.mpr ih.2
    have h5 := (h4 n).2
    have h6 : y ≠ k := fun h' => hk (h' ▸ mem_coe.mp hy)
    rwa [hn, ite_eq_right h6] at h5
  · intro h
    have h4 {v : ι} (hv : v ∈ S) : ρ.SameCycle l v := by
      obtain ⟨n, -, hn⟩ := (h.2 (mem_coe.mpr hl) (mem_coe.mpr hv)).exists_pow_eq'
      rw [← hn]
      clear hn
      have h5 : (τ ^ n) l ∈ S ∧ ρ.SameCycle l ((τ ^ n) l) := by
        induction n with
        | zero => exact ⟨hl, SameCycle.refl ρ l⟩
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          generalize (τ ^ n) l = v at ih
          refine ⟨mover_mem hτ ih.1, ?_⟩
          by_cases h6 : τ v = l
          · rw [h6]
          · rw [← h3 ih.1 h6]
            exact sameCycle_apply_right.mpr ih.2
      exact h5.2
    have h5 {v : ι} (hv : v ∈ insert k S) : ρ.SameCycle l v := by
      rcases mem_insert.mp hv with rfl | hv
      · rw [← h1]
        exact sameCycle_apply_left.mpr (SameCycle.refl ρ v)
      · exact h4 hv
    exact ⟨hb hρm, fun x hx y hy => (h5 (mem_coe.mp hx)).symm.trans (h5 (mem_coe.mp hy))⟩

/-- A fixed point is a cycle only if it is alone. -/
theorem cycle_alone (hk : k ∉ S) (hτ : τ ∈ movers S) :
    τ.IsCycleOn (insert k S : Finset ι) ↔ S = ∅ := by
  have hτk : τ k = k := mem_movers.mp hτ k hk
  refine ⟨fun h => eq_empty_iff_forall_notMem.mpr fun v hv => hk ?_, fun h => ?_⟩
  · have h1 := h.2 (mem_coe.mpr (mem_insert_self k S)) (mem_coe.mpr (mem_insert_of_mem hv))
    exact (h1.eq_of_left hτk).symm ▸ hv
  · subst h
    simpa using hτk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
