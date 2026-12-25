module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Leg

/-! Permutations of a finite set of marks by the image of one element, and the products of
the colour vectors along them. An element is removed from its cycle by a transposition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ+} {S : Finset ι} {k l : ι}
  {σ τ : Equiv.Perm ι}

/-- The permutations which fix everything outside `S`. -/
def movers (S : Finset ι) : Finset (Equiv.Perm ι) := univ.filter fun σ => ∀ v, v ∉ S → σ v = v

theorem mem_movers : σ ∈ movers S ↔ ∀ v, v ∉ S → σ v = v := by simp [movers]

theorem movers_empty : movers (∅ : Finset ι) = {1} := by
  ext σ
  simp only [mem_movers, notMem_empty, not_false_iff, forall_const, mem_singleton]
  exact ⟨fun h => Equiv.ext h, fun h => by simp [h]⟩

theorem mover_mem (hσ : σ ∈ movers S) (hk : k ∈ S) : σ k ∈ S := by
  by_contra h
  have h1 : σ k = k := σ.injective (mem_movers.mp hσ _ h)
  exact h (h1.symm ▸ hk)

theorem mover_swap (hl : l ∈ insert k S) (hτ : τ ∈ movers S) :
    Equiv.swap k l * τ ∈ movers (insert k S) := by
  refine mem_movers.mpr fun v hv => ?_
  have h1 : v ∉ S := fun h => hv (mem_insert_of_mem h)
  rw [Equiv.Perm.mul_apply, mem_movers.mp hτ v h1]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ mem_insert_self k S)) fun h => hv (h ▸ hl)

theorem mover_unswap (hσ : σ ∈ movers (insert k S)) :
    Equiv.swap k (σ k) * σ ∈ movers S := by
  refine mem_movers.mpr fun v hv => ?_
  rw [Equiv.Perm.mul_apply]
  by_cases h : v = k
  · rw [h, Equiv.swap_apply_right]
  · have h1 : σ v = v := mem_movers.mp hσ v fun h' => (mem_insert.mp h').elim h hv
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne h fun h' => h (σ.injective (h1.trans h'))

/-- A sum over permutations by the image of one element. -/
theorem sum_movers {R : Type*} [AddCommMonoid R] (hk : k ∉ S) (f : Equiv.Perm ι → R) :
    ∑ σ ∈ movers (insert k S), f σ =
      ∑ l ∈ insert k S, ∑ τ ∈ movers S, f (Equiv.swap k l * τ) := by
  have hmaps : ∀ σ ∈ movers (insert k S), σ k ∈ insert k S := fun σ hσ =>
    mover_mem hσ (mem_insert_self k S)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun l hl => ?_
  refine sum_nbij' (fun σ => Equiv.swap k l * σ) (fun τ => Equiv.swap k l * τ) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨h1, h2⟩ := mem_filter.mp hσ
    have h3 := mover_unswap h1
    rwa [h2] at h3
  · intro τ hτ
    exact mem_filter.mpr ⟨mover_swap hl hτ, by simp [mem_movers.mp hτ k hk]⟩
  · intro σ _
    simp [← mul_assoc]
  · intro τ _
    simp [← mul_assoc]
  · intro σ _
    simp [← mul_assoc]

/-- The product of the colour vectors along a permutation. -/
def lace (w r : ι → Fin N → ℂ) (S : Finset ι) (σ : Equiv.Perm ι) : ℂ := ∏ v ∈ S, w v ⬝ᵥ r (σ v)

theorem lace_close (w : ι → Fin N → ℂ) (w' : Fin N → ℂ) (hk : k ∉ S) (hτ : τ ∈ movers S) :
    lace w (update w k w') (insert k S) τ = (w k ⬝ᵥ w') * lace w w S τ := by
  rw [lace, prod_insert hk, mem_movers.mp hτ k hk, update_self]
  refine congrArg _ (prod_congr rfl fun v hv => ?_)
  have h1 : τ v ≠ k := fun h => hk (h ▸ mover_mem hτ hv)
  rw [update_of_ne h1]

theorem lace_step (w : ι → Fin N → ℂ) (w' : Fin N → ℂ) (hk : k ∉ S) (hl : l ∈ S)
    (hτ : τ ∈ movers S) : lace w (update w k w') (insert k S) (Equiv.swap k l * τ) =
      (w k ⬝ᵥ w l) * lace w (update w l w') S τ := by
  have hkl : l ≠ k := fun h => hk (h ▸ hl)
  rw [lace, prod_insert hk, Equiv.Perm.mul_apply, mem_movers.mp hτ k hk, Equiv.swap_apply_left,
    update_of_ne hkl]
  refine congrArg _ (prod_congr rfl fun v hv => ?_)
  have h1 : τ v ≠ k := fun h => hk (h ▸ mover_mem hτ hv)
  rw [Equiv.Perm.mul_apply]
  by_cases h : τ v = l
  · rw [h, Equiv.swap_apply_right, update_self, update_self]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h, update_of_ne h1, update_of_ne h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
