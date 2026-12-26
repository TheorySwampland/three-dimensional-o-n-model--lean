module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Result

/-! Permuting the slots of the untouched columns fixes the rest of a contraction
against any symmetric final table. Hence the corresponding directions can be averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition Table.Symmetric

variable {m b : ℕ} {A : Finset (Slot m b)} {V : Type}

def freeEquiv (A : Finset (Slot m b)) : Slot (spare A) b ≃ ↥(free A) :=
  Equiv.ofBijective (fun a => ⟨place A a,place_mem a⟩)
    ⟨fun _ _ h => place_inj (congrArg Subtype.val h),fun a => by
      have h : a.val ∈ univ.image (place A) := place_image.symm ▸ a.property
      obtain ⟨j,_,hj⟩ := mem_image.mp h
      exact ⟨j,Subtype.ext hj⟩⟩

def shuffle (π : Equiv.Perm (Slot (spare A) b)) : Equiv.Perm (Slot m b) :=
  π.extendDomain (freeEquiv A)

theorem shuffle_free (π : Equiv.Perm (Slot (spare A) b)) (a : Slot (spare A) b) :
    shuffle (A := A) π (place A a) = place A (π a) := by
  change π.extendDomain (freeEquiv A) ((freeEquiv A) a).val = _
  rw [Equiv.Perm.extendDomain_apply_subtype _ _ ((freeEquiv A) a).property]
  change (freeEquiv A (π ((freeEquiv A).symm (freeEquiv A a)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem shuffle_hit (π : Equiv.Perm (Slot (spare A) b)) (a : Slot m b) (h : a.1 ∈ hit A) :
    shuffle (A := A) π a = a :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (fun ha => mem_free.mp ha h)

theorem shuffle_rest (π : Equiv.Perm (Slot (spare A) b)) (a : Slot m b) :
    shuffle (A := A) π a ∈ Aᶜ ↔ a ∈ Aᶜ := by
  by_cases h : a ∈ free A
  · rw [shuffle,Equiv.Perm.extendDomain_apply_subtype _ _ h]
    exact iff_of_true (free_sub (freeEquiv A _).property) (free_sub h)
  · rw [shuffle,Equiv.Perm.extendDomain_apply_not_subtype _ _ h]

variable (L : (Fin b → V) → ℝ) (K : Family (Slot m b) V) (Z : (↥(Aᶜ) → V) → ℝ)

theorem power_split (x : Slot m b → V) (A : Finset (Slot m b)) :
    power L x = (∏ i ∈ hit A, L fun a => x (i,a)) * power L (x ∘ place A) := by
  rw [Table.Symmetric.power,← prod_mul_prod_compl (hit A)]
  refine congrArg _ ?_
  rw [← prod_coe_sort (hit A)ᶜ (fun i => L fun a => x (i,a)),
    ← (untouched A).prod_comp (fun i => L fun a => x (i.val,a))]
  rfl

/-- Factor containing the hit columns and all mixed blocks. -/
def rest (π : Finpartition A) (x : Slot m b → V) : ℝ :=
  (∏ i ∈ hit A, L fun a => x (i,a)) *
    ((∏ B ∈ π.parts, K B fun a => x a.val) * Z (fun a => x a.val))

theorem rest_shuffled (hZ : IsSymmetric Z) (π : Finpartition A)
    (σ : Equiv.Perm (Slot (spare A) b)) (x : Slot m b → V) :
    rest L K Z π (x ∘ shuffle (A := A) σ) = rest L K Z π x := by
  unfold rest
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun B hb => ?_) ?_)
  · exact congrArg L (funext fun a => congrArg x (shuffle_hit σ _ hi))
  · exact congrArg (K B) (funext fun a => congrArg x
      (shuffle_hit σ _ (touched (π.subset hb a.property))))
  · exact hZ ((shuffle (A := A) σ).subtypePerm (shuffle_rest σ)) fun a => x a.val

variable [Fintype V]

theorem average_free (hZ : IsSymmetric Z) (π : Finpartition A) :
    ∑ x : Slot m b → V, rest L K Z π x * symmetrize (power L) (x ∘ place A) =
      ∑ x : Slot m b → V, rest L K Z π x * power L (x ∘ place A) := by
  have h (σ : Equiv.Perm (Slot (spare A) b)) :
      ∑ x : Slot m b → V, rest L K Z π x * power L (fun a => x (place A (σ a))) =
        ∑ x : Slot m b → V, rest L K Z π x * power L (x ∘ place A) := by
    rw [← sum_permute (shuffle (A := A) σ)
      (fun x => rest L K Z π x * power L (x ∘ place A))]
    refine sum_congr rfl fun x _ => congrArg₂ (· * ·) (rest_shuffled L K Z hZ π σ x).symm ?_
    exact congrArg _ (funext fun a => congrArg x (shuffle_free σ a).symm)
  simp only [symmetrize,mul_div_assoc',mul_sum,Function.comp_apply,← sum_div]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'


theorem ordered [DecidableEq V] (hZ : IsSymmetric Z) (π : Finpartition A)
    (c : Finset (Slot m b) → ℝ) (hL : size L ≤ 1)
    (hK : ∀ B ∈ π.parts, ∀ (s : ↥B → Prop) [DecidablePred s],
      (∃ i, s i) → (∃ i, ¬s i) → Bound (bend s (K B)) (c B))
    (hπ : ∀ B ∈ π.parts, ¬Within Prod.fst B) :
    |∑ x : Slot m b → V, Table.Symmetric.power L x * Z (fun a => x a.val) *
      ∏ B ∈ π.parts, K B fun a => x a.val| ≤
      (∏ B ∈ π.parts, c B) * (size Z *
        size (symmetrize (Table.Symmetric.power (I := Fin (spare A)) L))) := by
  have he : (∑ x : Slot m b → V, Table.Symmetric.power L x * Z (fun a => x a.val) *
      ∏ B ∈ π.parts, K B fun a => x a.val) =
      ∑ x : Slot m b → V, rest L K Z π x * Table.Symmetric.power L (x ∘ place A) := by
    exact sum_congr rfl fun x _ => by rw [power_split L x A,rest]; ring
  rw [he,← average_free L K Z hZ π]
  refine le_trans (le_of_eq ?_) (entry_bound π L K Z _ c hL hK hπ)
  exact congrArg abs (sum_congr rfl fun x _ => by unfold rest; ring)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
