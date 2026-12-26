module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Step

/-! A matrix operation on disjoint input and output slots acts on a larger table
with the same operator norm. The positions are specified by an injection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Symmetric Table.Partition

variable {J V L : Type} [DecidableEq J] [Fintype J] [DecidableEq V] [Fintype V]
    [DecidableEq L] [Fintype L]
    {D A I : Finset J} {f : (J → V) → ℝ} {T : (L → V) → ℝ} {c : ℝ}
    {e : L → J}

omit [DecidableEq J] [Fintype J] [Fintype L] [DecidableEq L] [DecidableEq V] [Fintype V] in
theorem uses_extend (hf : Uses A f) (hd : Disjoint A D) {e : L → J}
    (he : ∀ a, e a ∈ D) (t : L → V) (x : J → V) :
    f (Function.extend e t x) = f x :=
  hf _ _ fun a ha => Function.extend_apply' _ _ _ (by
    rintro ⟨b,rfl⟩; exact disjoint_left.mp hd ha (he b))

omit [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L] [DecidableEq V] [Fintype V] in
theorem uses_extend_left (hf : Uses A f) (hd : Disjoint A D)
    {L' : Type} {u : L' → J} (he : ∀ a, e a ∈ D)
    (s : L' → V) (t : L → V) (x : J → V) :
    f (Function.extend u s (Function.extend e t x)) = f (Function.extend u s x) := by
  refine hf _ _ fun a ha => ?_
  have he' : ¬∃ l, e l = a := by rintro ⟨l,rfl⟩; exact disjoint_left.mp hd ha (he l)
  unfold Function.extend
  split_ifs <;> rfl

omit [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L] [DecidableEq V] [Fintype V] in
theorem extend_comp (he : Function.Injective e) (s : L → Prop) [DecidablePred s]
    (t : {a // s a} → V) (y : {a // ¬s a} → V) (x : J → V) :
    (Function.extend (fun a : {a // s a} => e a.val) t
      (Function.extend (fun a : {a // ¬s a} => e a.val) y x)) ∘ e =
        fun a => if h : s a then t ⟨a,h⟩ else y ⟨a,h⟩ := by
  funext a
  by_cases ha : s a
  · rw [dite_eq_left ha]
    exact (he.comp Subtype.val_injective).extend_apply t _ ⟨a,ha⟩
  · rw [dite_eq_right ha,Function.comp_apply,Function.extend_apply' _ _ _ (by
      rintro ⟨l,h⟩; exact ha ((he h) ▸ l.property))]
    exact (he.comp Subtype.val_injective).extend_apply y _ ⟨a,ha⟩

omit [DecidableEq V] [Fintype V] [Fintype J] [DecidableEq L] in
theorem split_image (he : univ.image e = D) (hi : I ⊆ D) :
    univ.image (fun a : {a // e a ∈ I} => e a.val) = I ∧
      univ.image (fun a : {a // e a ∉ I} => e a.val) = D \ I := by
  constructor
  · ext i
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact a.property
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp (he ▸ hi h : i ∈ univ.image e)
      exact mem_image.mpr ⟨⟨a,h⟩,mem_univ _,rfl⟩
  · ext i
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨he ▸ mem_image_of_mem _ (mem_univ _),a.property⟩
    · intro h
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      rw [← he] at ha
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨⟨a,hb⟩,mem_univ _,rfl⟩


theorem Step.of_bend (hi : I ⊆ D) (he : Function.Injective e) (hd : univ.image e = D)
    (h : Bound (bend (fun a => e a ∈ I) T) c) :
    Step D I (fun x => T (x ∘ e)) c := by
  refine ⟨hi,?_,h.1,fun A hA f hf x => ?_⟩
  · exact fun _ _ h => congrArg T (funext fun a => h _ (hd ▸ mem_image_of_mem _ (mem_univ a)))
  let e₁ := fun a : {a // e a ∈ I} => e a.val
  let e₂ := fun a : {a // e a ∉ I} => e a.val
  have h₁ : Function.Injective e₁ := he.comp Subtype.val_injective
  have h₂ : Function.Injective e₂ := he.comp Subtype.val_injective
  obtain ⟨hr,hc⟩ := split_image hd hi
  have hu (a) : e₂ a ∈ D \ I := hc ▸ mem_image_of_mem e₂ (mem_univ a)
  let u (t : {a // e a ∈ I} → V) := f (Function.extend e₁ t x)
  have hb := pow_le_pow_left₀ (size_nonneg _) (h.image u) 2
  rw [mul_pow,size_sq,size_sq] at hb
  have heq (g : (J → V) → ℝ) (x : J → V) :
      sumOver I g x = ∑ t, g (Function.extend e₁ t x) :=
    (congrArg (fun D => sumOver D g x) hr.symm).trans (sumOver_image h₁ _ _)
  rw [← hc,sumOver_image h₂]
  simp_rw [heq]
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun y _ => congrArg (· ^ 2) (sum_congr rfl fun t _ => ?_)
  rw [uses_extend_left hf hA hu t y x,extend_comp he (fun a => e a ∈ I),mul_comm]
  rfl

theorem Step.of_size (hi : I ⊆ D) (he : Function.Injective e) (hd : univ.image e = D)
    (h : size T ≤ c) : Step D I (fun x => T (x ∘ e)) c :=
  Step.of_bend hi he hd ((isCross_bound.bending _ _).mono h)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
