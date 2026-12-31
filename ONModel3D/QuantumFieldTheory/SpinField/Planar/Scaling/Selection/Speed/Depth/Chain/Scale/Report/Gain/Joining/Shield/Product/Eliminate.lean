module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Order

/-! Normalize the ordered sample and identify its local expectations.
Differences in the spin data outside a closed set of coordinates
cannot change any of these expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

namespace Ordered

variable {I Ω : Type} {A : I → Type} [∀ i, Fintype (A i)]
    {K : Ordered I A Ω} {σ τ : Ω} {B : Finset I}

def Uses (B : Finset I) (f : (∀ i, A i) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ B, x i = y i) → f x = f y

def Closed (K : Ordered I A Ω) (B : Finset I) : Prop :=
  ∀ σ i, i ∈ B → ∀ x y, (∀ j ∈ B, x j = y j) → K.kernel i σ x = K.kernel i σ y

variable {f g : (∀ i, A i) → ℝ} {i : I}

omit [∀ i, Fintype (A i)] in
theorem Uses.ignore (h : Uses B f) (hi : i ∉ B) (w : (∀ i, A i)) (y : A i) :
    f (Function.update w i y) = f w :=
  h _ _ fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..

theorem Uses.outside (h : Uses B f) (hi : i ∉ B) (K : Ordered I A Ω) (σ : Ω) :
    K.refresh σ i f = f := by
  funext w
  simp only [refresh,h.ignore hi,Law.mean_const]

theorem Closed.refresh (hc : K.Closed B) (h : Uses B f) (σ : Ω) (i : I) :
    Uses B (K.refresh σ i f) := by
  by_cases hi : i ∈ B
  · intro x y he
    rw [Ordered.refresh,Ordered.refresh,hc σ i hi x y he]
    refine congrArg (K.kernel i σ y).mean (funext fun z => h _ _ ?_)
    intro j hj
    by_cases hij : j = i
    · subst j
      simp only [Function.update_self]
    rw [Function.update_of_ne hij,Function.update_of_ne hij,he j hj]
  rw [h.outside hi]
  exact h

variable [Fintype I] (w₀ : (∀ i, A i))

theorem eval_one (K : Ordered I A Ω) (σ : Ω) (S : Finset I) :
    K.eval σ w₀ S (fun _ => 1) = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact K.eval_empty σ w₀ _
    obtain ⟨j,hj,ht⟩ := exists_max_image S K.level hs
    rw [K.remove σ w₀ hj ht]
    exact Eq.trans (congrArg (K.eval σ w₀ (S.erase j))
      (funext fun w => (K.kernel j σ w).mean_const 1)) (ih _ (erase_ssubset hj))

theorem Closed.same (hc : K.Closed B)
    (he : ∀ i ∈ B, K.kernel i σ = K.kernel i τ) (S : Finset I) (hf : Uses B f) :
    K.eval σ w₀ S f = K.eval τ w₀ S f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [eval_empty,eval_empty]
    obtain ⟨j,hj,ht⟩ := exists_max_image S K.level hs
    have hr : K.refresh σ j f = K.refresh τ j f := by
      by_cases hb : j ∈ B
      · unfold Ordered.refresh
        rw [he j hb]
      rw [hf.outside hb,hf.outside hb]
    rw [K.remove σ w₀ hj ht,K.remove τ w₀ hj ht,hr]
    exact ih _ (erase_ssubset hj) (hc.refresh hf τ j)

variable [∀ i, Nonempty (A i)]

def law (K : Ordered I A Ω) (σ : Ω) : Law (∀ i, A i) where
  mass := K.mass σ
  positive _ := prod_pos fun i _ => (K.kernel i σ _).positive _
  total := by
    let w : (∀ i, A i) := fun _ => Classical.ofNonempty
    simpa only [eval_all,mul_one] using eval_one w K σ univ

theorem Closed.local_mean (hc : K.Closed B)
    (he : ∀ i ∈ B, K.kernel i σ = K.kernel i τ) (hf : Uses B f) :
    (K.law σ).mean f = (K.law τ).mean f := by
  let w : (∀ i, A i) := fun _ => Classical.ofNonempty
  simpa only [eval_all,law,Law.mean] using hc.same w he univ hf

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
