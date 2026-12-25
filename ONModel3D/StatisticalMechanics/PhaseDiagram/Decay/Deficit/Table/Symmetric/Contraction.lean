module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Gram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Marginal

/-! The contraction of two tensor powers after a permutation of the factors in
every slot. Each factor which is moved gains the operator bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

variable {I ρ V : Type} [Fintype I] [DecidableEq I] [Fintype ρ] [DecidableEq ρ]
  [Fintype V] [DecidableEq V]

/-- The contraction of two tensor powers along slotwise permutations. -/
def contraction (A : (ρ → V) → ℝ) (σ : ρ → Equiv.Perm I) : ℝ :=
  ∑ x : I × ρ → V, power A x * power A fun q => x (σ q.2 q.1, q.2)

omit [Fintype I] [DecidableEq I] [Fintype ρ] [DecidableEq ρ] [Fintype V] [DecidableEq V] in
theorem glue_extend (p : ρ → Prop) [DecidablePred p] (i : I) (t : {a // ¬p a} → V)
    (x : I × ρ → V) (σ : ρ → Equiv.Perm I) (h : ∀ a, p a ↔ σ a i ≠ i) :
    (fun a => Function.extend (fun a : {a // ¬p a} => (i, a.1)) t x (i, a)) =
        glue p (fun a => x (i, a.1)) t ∧
      (fun a => Function.extend (fun a : {a // ¬p a} => (i, a.1)) t x (σ a i, a)) =
        glue p (fun a => x (σ a.1 i, a.1)) t := by
  have inj : Function.Injective fun a : {a // ¬p a} => (i, a.1) := fun a b e =>
    Subtype.ext (congrArg Prod.snd e)
  constructor
  · ext a
    by_cases c : p a
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨b, e⟩; obtain rfl : b.1 = a := congrArg Prod.snd e; exact b.2 c)]
      simp [glue, c]
    · exact (inj.extend_apply t x ⟨a, c⟩).trans (by simp [glue, c])
  · ext a
    by_cases c : p a
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨b, e⟩; obtain rfl : b.1 = a := congrArg Prod.snd e; exact b.2 c)]
      simp [glue, c]
    · have e : σ a i = i := not_not.1 fun n => c ((h a).2 n)
      rw [e]
      exact (inj.extend_apply t x ⟨a, c⟩).trans (by simp [glue, c])

/-- Every contraction is at most the product of the square norms of the partial
Gram matrices of its factors. -/
theorem abs_contraction_le (A : (ρ → V) → ℝ) (σ : ρ → Equiv.Perm I) :
    |contraction A σ| ≤ ∏ i, Real.sqrt (∑ u, ∑ w, gram (fun a => σ a i ≠ i) A u w ^ 2) := by
  classical
  rcases isEmpty_or_nonempty (I × ρ → V) with hE | ⟨⟨x₀⟩⟩
  · simp only [contraction, univ_eq_empty, sum_empty, abs_zero]
    exact prod_nonneg fun _ _ => Real.sqrt_nonneg _
  let f (i : I) (x : I × ρ → V) : ℝ := A (fun a => x (i, a)) * A fun a => x (σ a i, a)
  let L (i : I) : Finset (I × ρ) := univ.filter fun q => q.1 = i ∨ q.1 = σ q.2 i
  let D : Finset (I × ρ) := univ.filter fun q => σ q.2 q.1 = q.1
  let Ψ (i : I) (x : I × ρ → V) : ℝ :=
    gram (fun a => σ a i ≠ i) A (fun a => x (i, a.1)) fun a => x (σ a.1 i, a.1)
  have hf (i) : Uses (L i) (f i) := fun x y e => by
    have h1 : (fun a => x (i, a)) = fun a => y (i, a) := funext fun a => e _ (by simp [L])
    have h2 : (fun a => x (σ a i, a)) = fun a => y (σ a i, a) := funext fun a => e _ (by simp [L])
    simp only [f, h1, h2]
  have hΨ (i) : Uses (L i) fun x => |Ψ i x| := fun x y e => by
    have h1 : (fun a : {a // σ a i ≠ i} => x (i, a.1)) = fun a => y (i, a.1) :=
      funext fun a => e _ (by simp [L])
    have h2 : (fun a : {a // σ a i ≠ i} => x (σ a.1 i, a.1)) = fun a => y (σ a.1 i, a.1) :=
      funext fun a => e _ (by simp [L])
    simp only [Ψ, h1, h2]
  have loop : sumOver D (fun x => ∏ i, f i x) = fun x => ∏ i, Ψ i x := by
    ext x
    rw [sumOver_prod hf D]
    · refine prod_congr rfl fun i _ => ?_
      have im : D ∩ L i = univ.image fun a : {a // ¬σ a i ≠ i} => (i, a.1) := by
        ext ⟨k, a⟩
        simp only [D, L, mem_inter, mem_filter, mem_univ, true_and, mem_image, Subtype.exists,
          Prod.mk.injEq, exists_prop, not_not]
        constructor
        · rintro ⟨h, rfl | rfl⟩
          · exact ⟨a, h, rfl, rfl⟩
          · have := (σ a).injective h
            exact ⟨a, this, this.symm, rfl⟩
        · rintro ⟨b, h, rfl, rfl⟩; exact ⟨h, .inl rfl⟩
      rw [im, sumOver_image fun a b e => Subtype.ext (congrArg Prod.snd e)]
      refine sum_congr rfl fun t _ => ?_
      obtain ⟨h1, h2⟩ := glue_extend (fun a => σ a i ≠ i) i t x σ fun _ => Iff.rfl
      simp only [f, h1, h2]
    · rintro ⟨k, a⟩ hq
      have hq : σ a k = k := by simpa [D] using hq
      refine ⟨k, fun j => ?_⟩
      simp only [L, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact h.symm
        · exact (σ a).injective (h.symm.trans hq.symm)
      · exact fun h => .inl h.symm
  have total : contraction A σ = sumOver Dᶜ (fun x => ∏ i, Ψ i x) x₀ := by
    rw [← loop, ← sumOver_union disjoint_compl_left, union_comm, union_compl, sumOver_univ]
    exact sum_congr rfl fun x _ => (prod_mul_distrib (s := univ)).symm
  rw [total]
  refine (abs_sumOver_le _ _ _).trans ?_
  simp_rw [abs_prod]
  refine (sumOver_prod_le hΨ (fun _ _ => abs_nonneg _) Dᶜ ?_ x₀).trans (le_of_eq ?_)
  · rintro ⟨k, a⟩ hq
    have hq : σ a k ≠ k := by simpa [D] using hq
    refine ⟨k, (σ a).symm k, fun e => hq (by nth_rw 1 [e]; simp), fun j => ?_⟩
    simp only [L, mem_filter, mem_univ, true_and]
    rw [eq_comm, Equiv.eq_symm_apply, eq_comm (a := k)]
  · refine prod_congr rfl fun i _ => congrArg _ ?_
    let e : {a // σ a i ≠ i} ⊕ {a // σ a i ≠ i} → I × ρ :=
      Sum.elim (fun a => (i, a.1)) fun a => (σ a.1 i, a.1)
    have inj : Function.Injective e := by
      rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      · exact congrArg _ (Subtype.ext h.2)
      · exact absurd (h.2 ▸ h.1.symm) b.2
      · exact absurd h.1 a.2
      · exact congrArg _ (Subtype.ext h.2)
    have im : Dᶜ ∩ L i = univ.image e := by
      ext ⟨k, a⟩
      simp only [D, L, mem_inter, mem_compl, mem_filter, mem_univ, true_and, mem_image, Sum.exists,
        Subtype.exists, e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · exact .inl ⟨a, h, rfl, rfl⟩
        · exact .inr ⟨a, fun c => h (congrArg _ c), rfl, rfl⟩
      · rintro (⟨b, h, rfl, rfl⟩ | ⟨b, h, rfl, rfl⟩)
        · exact ⟨h, .inl rfl⟩
        · exact ⟨fun c => h ((σ b).injective c), .inr rfl⟩
    rw [im, sumOver_image inj, ← (Equiv.sumArrowEquivProdArrow _ _ V).symm.sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    have h1 : (fun a : {a // σ a i ≠ i} => Function.extend e (Sum.elim u w) x₀ (i, a.1)) = u :=
      funext fun a => inj.extend_apply _ x₀ (Sum.inl a)
    have h2 : (fun a : {a // σ a i ≠ i} => Function.extend e (Sum.elim u w) x₀ (σ a.1 i, a.1)) =
        w := funext fun a => inj.extend_apply _ x₀ (Sum.inr a)
    rw [sq_abs]
    exact congrArg (· ^ 2) (congrArg₂ (gram (fun a => σ a i ≠ i) A) h1 h2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
