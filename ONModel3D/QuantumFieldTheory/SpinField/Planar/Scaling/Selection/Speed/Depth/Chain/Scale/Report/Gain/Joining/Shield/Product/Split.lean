module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Eliminate

/-! Disjoint collections of private coordinates are independent at fixed
spins provided each collection contains every dependency of its rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

namespace Ordered

variable {I Ω T : Type} {A : I → Type} [∀ i, Fintype (A i)]
    {K : Ordered I A Ω} {B C : Finset I}

theorem Closed.union (h : K.Closed B) (g : K.Closed C) : K.Closed (B ∪ C) := by
  intro σ i hi x y he
  rcases mem_union.mp hi with hi|hi
  · exact h σ i hi x y (fun j hj => he j (mem_union_left _ hj))
  exact g σ i hi x y (fun j hj => he j (mem_union_right _ hj))

variable {f g : (∀ i, A i) → ℝ}

theorem refresh_mul (K : Ordered I A Ω) (σ : Ω) (i : I) (hd : Disjoint B C)
    (hf : Uses B f) (hg : Uses C g) :
    K.refresh σ i (fun w => f w * g w) =
      fun w => K.refresh σ i f w * K.refresh σ i g w := by
  by_cases hi : i ∈ B
  · have hn : i ∉ C := disjoint_left.mp hd hi
    rw [hg.outside hn]
    funext w
    simp only [refresh,hg.ignore hn,Law.mean_mul_const]
  rw [hf.outside hi]
  funext w
  simp only [refresh,hf.ignore hi,Law.mean_const_mul]

variable [Fintype I]

theorem eval_mul (σ : Ω) (w₀ : (∀ i, A i)) (S : Finset I) (hb : K.Closed B) (hc : K.Closed C)
    (hd : Disjoint B C) (hf : Uses B f) (hg : Uses C g) :
    K.eval σ w₀ S (fun w => f w * g w) = K.eval σ w₀ S f * K.eval σ w₀ S g := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp only [eval_empty]
    obtain ⟨i,hi,ht⟩ := exists_max_image S K.level hs
    rw [K.remove σ w₀ hi ht _,K.remove σ w₀ hi ht f,K.remove σ w₀ hi ht g,
      K.refresh_mul σ i hd hf hg]
    exact ih _ (erase_ssubset hi) (hb.refresh hf σ i) (hc.refresh hg σ i)

variable [∀ i, Nonempty (A i)]

theorem mean_mul (σ : Ω) (hb : K.Closed B) (hc : K.Closed C)
    (hd : Disjoint B C) (hf : Uses B f) (hg : Uses C g) :
    (K.law σ).mean (fun w => f w * g w) = (K.law σ).mean f * (K.law σ).mean g := by
  let w : (∀ i, A i) := fun _ => Classical.ofNonempty
  simpa only [eval_all,law,Law.mean] using eval_mul σ w univ hb hc hd hf hg

theorem mean_product (σ : Ω) (S : Finset T) (R : T → Finset I) (F : T → (∀ i, A i) → ℝ)
    (hc : ∀ t ∈ S, K.Closed (R t)) (hf : ∀ t ∈ S, Uses (R t) (F t))
    (hd : (S : Set T).Pairwise fun t s => Disjoint (R t) (R s)) :
    (K.law σ).mean (fun w => ∏ t ∈ S, F t w) = ∏ t ∈ S, (K.law σ).mean (F t) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    have hi := mem_insert_self t S
    have hj (s : T) (h : s ∈ S) : s ∈ insert t S := mem_insert_of_mem h
    have h₁ : K.Closed (S.biUnion R) := by
      intro y i h x z he
      obtain ⟨s,hs,hh⟩ := mem_biUnion.mp h
      exact hc s (hj _ hs) y i hh x z (fun j h => he j (mem_biUnion.mpr ⟨s,hs,h⟩))
    have h₂ : Uses (S.biUnion R) (fun w => ∏ s ∈ S, F s w) := by
      intro x y he
      exact prod_congr rfl (fun s hs => hf s (hj _ hs) x y
        (fun j h => he j (mem_biUnion.mpr ⟨s,hs,h⟩)))
    have h₃ : Disjoint (R t) (S.biUnion R) := by
      refine disjoint_left.mpr fun i hi' h => ?_
      obtain ⟨s,hs,hh⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd hi (hj _ hs) (ne_of_mem_of_not_mem hs ht).symm) hi' hh
    simp only [prod_insert ht]
    rw [mean_mul σ (hc _ hi) h₁ h₃ (hf _ hi) h₂]
    exact congrArg (_ * ·) (ih (fun s h => hc s (hj _ h)) (fun s h => hf s (hj _ h))
      (hd.mono (fun _ h => hj _ h)))

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
