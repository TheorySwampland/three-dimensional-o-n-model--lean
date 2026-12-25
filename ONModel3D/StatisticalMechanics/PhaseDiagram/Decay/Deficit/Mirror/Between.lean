module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Slab

/-! Disjoint slabs with arbitrary intervening factors. Intervening factors may overlap one
another. Each such factor lies wholly to one side of each separated insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift
open Source (Within Steep Cancels moved gain)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {a b c d : ℤ} {F G : SpinConfiguration N → ℝ} {A B : ℝ}

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}
  {u v : ι → ℤ} {p q : κ → ℤ} {X : ι → SpinConfiguration N → ℝ}
  {Y : κ → SpinConfiguration N → ℝ} {C : ι → ℝ} {D : κ → ℝ}

theorem within_prod (h : ∀ j ∈ t, Within n a b (Y j)) :
    Within n a b (∏ j ∈ t, Y j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [prod_empty]; exact within_one
  | insert j t hj ih =>
    rw [prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))

theorem SlabBound.of_prod (hr : IsReflectionPositiveState ν.toMeasure) (hab : a ≤ b)
    (hY : ∀ j ∈ t, Within n (p j) (q j) (Y j))
    (hD : ∀ j ∈ t, ∀ σ, |Y j σ| ≤ D j)
    (ht : ∀ j ∈ t, a ≤ p j ∧ q j ≤ b) :
    SlabBound ν n a b (∏ j ∈ t, Y j) (∏ j ∈ t, D j) := by
  refine .of_within hr hab (within_prod fun j hj =>
    (hY j hj).mono (ht j hj).1 (ht j hj).2) fun σ => ?_
  rw [Finset.prod_apply, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => hD j hj σ

/-- An arbitrary number of factors can lie between the slabs. They pay their suprema. -/
theorem SlabBound.between (hr : IsReflectionPositiveState ν.toMeasure) (hab : a ≤ b)
    (hX : ∀ i ∈ s, SlabBound ν n (u i) (v i) (X i) (C i))
    (hs : ∀ i ∈ s, a ≤ u i ∧ v i ≤ b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≤ u j ∨ v j ≤ u i)
    (hY : ∀ j ∈ t, Within n (p j) (q j) (Y j))
    (hD : ∀ j ∈ t, ∀ σ, |Y j σ| ≤ D j)
    (ht : ∀ j ∈ t, a ≤ p j ∧ q j ≤ b)
    (hp : ∀ i ∈ s, ∀ j ∈ t, q j ≤ u i ∨ v i ≤ p j) :
    SlabBound ν n a b ((∏ i ∈ s, X i) * ∏ j ∈ t, Y j) ((∏ i ∈ s, C i) * ∏ j ∈ t, D j) := by
  classical
  induction s using Finset.strongInduction generalizing a t with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | he
    · simpa using SlabBound.of_prod hr hab hY hD ht
    obtain ⟨i, hi, hm⟩ := exists_min_image s (fun i => u i + v i) he
    let L := fun j => q j ≤ u i
    have hL := SlabBound.of_prod (t := t.filter L) hr (hs i hi).1
      (fun j hj => hY j (mem_filter.1 hj).1) (fun j hj => hD j (mem_filter.1 hj).1)
      (fun j hj => ⟨(ht j (mem_filter.1 hj).1).1, (mem_filter.1 hj).2⟩)
    have h₀ := (hX i hi).order
    have h₁ := @ih (s.erase i) (erase_ssubset hi) (v i) (t.filter (fun j => ¬ L j)) (hs i hi).2
      (fun j hj => hX j (mem_of_mem_erase hj)) (fun j hj => ?_)
      (fun j hj k hk => hd j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
      (fun j hj => hY j (mem_filter.1 hj).1) (fun j hj => hD j (mem_filter.1 hj).1)
      (fun j hj => ⟨(hp i hi j (mem_filter.1 hj).1).resolve_left (mem_filter.1 hj).2,
        (ht j (mem_filter.1 hj).1).2⟩)
      (fun k hk j hj => hp k (mem_of_mem_erase hk) j (mem_filter.1 hj).1)
    · rw [← mul_prod_erase _ _ hi, ← mul_prod_erase s C hi, ← prod_filter_mul_prod_filter_not t L Y,
        ← prod_filter_mul_prod_filter_not t L D]
      convert (hL.mul (hX i hi)).mul h₁ using 1 <;> ring
    · obtain ⟨hne, hj⟩ := mem_erase.1 hj
      refine ⟨?_, (hs j hj).2⟩
      have h₂ := (hX j hj).order
      have h₃ := hm j hj
      rcases hd i hi j hj hne.symm with h | h
      · exact h
      · omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
