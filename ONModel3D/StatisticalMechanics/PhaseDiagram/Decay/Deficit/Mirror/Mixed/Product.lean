module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Pair

/-! Multiplicativity of the mixed norm under disjoint tensor products. The estimate also
allows a restriction to an arbitrary subset of the product domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open Table.Partition (size size_sq size_nonneg size_sum abs_sum_le)

variable {α β : Type} [DecidableEq β] {X : Finset α} {p : α → β} {F : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V Y : ι → Type}
  [∀ i, DecidableEq (Y i)]

theorem mass_product_sq {U : ∀ i, Finset (V i)} {q : ∀ i, V i → Y i} {G : ∀ i, V i → ℝ}
    (u : α → ∀ i, V i) (hu : ∀ x ∈ X, ∀ i, u x i ∈ U i)
    (hi : Set.InjOn u X) (hp : ∀ x ∈ X, ∀ y ∈ X, p x = p y → ∀ i, q i (u x i) = q i (u y i))
    (hf : ∀ x ∈ X, |F x| ≤ ∏ i, |G i (u x i)|) :
    mass X p F ^ 2 ≤ ∏ i, mass (U i) (q i) (G i) ^ 2 := by
  classical
  let f := fun z : α × α => fun i => (u z.1 i,u z.2 i)
  have hj : Set.InjOn f (copies X p) := by
    intro z hz z' hz' he
    obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_copies.1 hz
    obtain ⟨⟨h₁',h₂'⟩,_⟩ := mem_copies.1 hz'
    exact Prod.ext (hi h₁ h₁' (funext fun i => congrArg Prod.fst (congrFun he i)))
      (hi h₂ h₂' (funext fun i => congrArg Prod.snd (congrFun he i)))
  have hsub : (copies X p).image f ⊆ Fintype.piFinset (fun i => copies (U i) (q i)) := by
    intro z hz
    obtain ⟨p,hp',rfl⟩ := mem_image.1 hz
    obtain ⟨⟨h₁,h₂⟩,e⟩ := mem_copies.1 hp'
    exact Fintype.mem_piFinset.2 fun i =>
      mem_copies.2 ⟨⟨hu _ h₁ i,hu _ h₂ i⟩,hp _ h₁ _ h₂ e i⟩
  simp only [mass_sq_copies]
  rw [prod_univ_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => prod_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [sum_image hj]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_copies.1 hz
  rw [prod_mul_distrib]
  exact mul_le_mul (hf _ h₁) (hf _ h₂) (abs_nonneg _) (prod_nonneg fun _ _ => abs_nonneg _)

theorem mass_product {U : ∀ i, Finset (V i)} {q : ∀ i, V i → Y i} {G : ∀ i, V i → ℝ}
    (u : α → ∀ i, V i) (hu : ∀ x ∈ X, ∀ i, u x i ∈ U i)
    (hi : Set.InjOn u X) (hp : ∀ x ∈ X, ∀ y ∈ X, p x = p y → ∀ i, q i (u x i) = q i (u y i))
    (hf : ∀ x ∈ X, |F x| ≤ ∏ i, |G i (u x i)|) :
    mass X p F ≤ ∏ i, mass (U i) (q i) (G i) := by
  refine le_of_sq_le_sq ?_ (prod_nonneg fun _ _ => mass_nonneg _ _ _)
  rw [← prod_pow]
  exact mass_product_sq u hu hi hp hf

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (Y i)] in
theorem mass_sub {γ δ : Type} [DecidableEq δ] {U : Finset γ} {q : γ → δ} {G : γ → ℝ}
    (u : α → γ) (hu : ∀ x ∈ X, u x ∈ U) (hi : Set.InjOn u X)
    (hp : ∀ x ∈ X, ∀ y ∈ X, p x = p y → q (u x) = q (u y))
    (hf : ∀ x ∈ X, |F x| ≤ |G (u x)|) : mass X p F ≤ mass U q G := by
  have h := mass_product (ι := Unit) (V := fun _ => γ) (Y := fun _ => δ)
    (U := fun _ => U) (q := fun _ => q) (G := fun _ => G) (p := p) (F := F)
    (fun x _ => u x) (fun x hx _ => hu x hx)
    (fun _ hx _ hy he => hi hx hy (congrFun he ())) (fun x hx y hy e _ => hp x hx y hy e)
    (fun x hx => by simpa using hf x hx)
  simpa using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
