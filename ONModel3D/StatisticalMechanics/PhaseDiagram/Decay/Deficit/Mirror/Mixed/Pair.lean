module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Basic

/-! Cauchy on both sides of the mirror, sharing only the fine data. The physical
assignments can be any subset of the possible paired assignments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open Table.Partition (size size_sq size_nonneg size_sum abs_sum_le)

variable {α β : Type} [DecidableEq β] {X : Finset α} {p : α → β} {F : α → ℝ}

variable {γ δ : Type} {Y : Finset γ} {q : γ → β} {G : γ → ℝ}

/-- Independent sums in each fiber, sharing the same projected datum. -/
theorem fiber_pair (X : Finset α) (p : α → β) (F : α → ℝ)
    (Y : Finset γ) (q : γ → β) (G : γ → ℝ) (b : β) :
    fiber X p F b * fiber Y q G b =
      ∑ z ∈ X ×ˢ Y with p z.1 = b ∧ q z.2 = b, |F z.1| * |G z.2| := by
  have he : ((X ×ˢ Y).filter fun z => p z.1 = b ∧ q z.2 = b) =
      (X.filter (fun x => p x = b)) ×ˢ (Y.filter (fun y => q y = b)) := by
    ext z
    simp only [mem_filter, mem_product]
    tauto
  rw [fiber, fiber, he, sum_product, sum_mul_sum]

/-- The fine variables are counted just once by Cauchy. -/
theorem paired_le (X : Finset α) (p : α → β) (F : α → ℝ)
    (Y : Finset γ) (q : γ → β) (G : γ → ℝ) :
    ∑ z ∈ X ×ˢ Y with p z.1 = q z.2, |F z.1| * |G z.2| ≤ mass X p F * mass Y q G := by
  let V := X.image p ∪ Y.image q
  have hX (x) (hx : x ∈ X) : p x ∈ V := mem_union_left _ (mem_image_of_mem _ hx)
  have hY (y) (hy : y ∈ Y) : q y ∈ V := mem_union_right _ (mem_image_of_mem _ hy)
  rw [mass_eq_size hX, mass_eq_size hY]
  refine le_trans ?_ (abs_sum_le (fun b : ↥V => fiber X p F b) (fun b => fiber Y q G b))
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  rw [sum_coe_sort V (fun b => fiber X p F b * fiber Y q G b),
    ← sum_fiberwise_of_maps_to (t := V) (g := fun z : α × γ => p z.1) (fun z hz =>
      hX z.1 (mem_product.1 (mem_filter.1 hz).1).1)]
  refine sum_congr rfl fun b _ => ?_
  rw [fiber_pair, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter]
  aesop

theorem pair_inj {Z : Finset δ} {u : δ → α} {v : δ → γ} {H : δ → ℝ}
    (hu : ∀ z ∈ Z, u z ∈ X) (hv : ∀ z ∈ Z, v z ∈ Y)
    (hi : ∀ z ∈ Z, ∀ z' ∈ Z, u z = u z' → v z = v z' → z = z')
    (he : ∀ z ∈ Z, p (u z) = q (v z))
    (hb : ∀ z ∈ Z, |H z| ≤ |F (u z)| * |G (v z)|) :
    |∑ z ∈ Z, H z| ≤ mass X p F * mass Y q G := by
  classical
  let f := fun z => (u z,v z)
  have hf : Set.InjOn f Z := fun z hz z' hz' ht =>
    hi z hz z' hz' (congrArg Prod.fst ht) (congrArg Prod.snd ht)
  have hs : Z.image f ⊆ (X ×ˢ Y).filter (fun z => p z.1 = q z.2) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨mem_product.2 ⟨hu k hk,hv k hk⟩,he k hk⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  refine le_trans ?_ (paired_le X p F Y q G)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs
    fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [sum_image hf]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
