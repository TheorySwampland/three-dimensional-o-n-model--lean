module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Eliminate

/-! A private coordinate can be resampled in the full ordered trial before
any later observations are introduced. Later coordinates integrate to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω T B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {σ : Ω}

def Earlier (K : Ordered I A Ω) (l : ℕ) (x y : (∀ i, A i)) : Prop :=
  ∀ i, K.level i < l → x i = y i

variable {l : ℕ} {i : I} {f : (∀ i, A i) → ℝ}

omit [Fintype I] [∀ i, Nonempty (A i)] in
theorem refresh_twice (K : Ordered I A Ω) (σ : Ω) (i : I) (f : (∀ i, A i) → ℝ) :
    K.refresh σ i (K.refresh σ i f) = K.refresh σ i f := by
  funext w
  have h (y : A i) : K.refresh σ i f (Function.update w i y) = K.refresh σ i f w := by
    have he := K.earlier i σ (Function.update w i y) w
      (fun j hj => Function.update_of_ne (fun h => (ne_of_lt hj) (congrArg K.level h)) ..)
    simp only [Ordered.refresh,he,Function.update_idem]
  rw [Ordered.refresh]
  simp only [h,Law.mean_const]

omit [∀ i, Nonempty (A i)] in
private theorem eval_refresh (σ : Ω) (w₀ : (∀ i, A i)) (hi : K.level i = l)
    (hf : ∀ x y, Earlier K (l+1) x y → f x = f y) (S : Finset I) (hs : i ∈ S) :
    K.eval σ w₀ S f = K.eval σ w₀ S (K.refresh σ i f) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨j,hj,ht⟩ := exists_max_image S K.level ⟨i,hs⟩
    by_cases h : K.level j ≤ l
    · have hm : ∀ k ∈ S, K.level k ≤ K.level i := fun k hk =>
        (ht k hk).trans (h.trans_eq hi.symm)
      rw [K.remove σ w₀ hs hm f,K.remove σ w₀ hs hm (K.refresh σ i f),refresh_twice]
    let R := univ.filter fun k => K.level k ≤ l
    have hjR : j ∉ R := by simp [R,h]
    have hu : Ordered.Uses R f :=
      fun x y he => hf x y fun k hk => he k (mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ hk⟩)
    have hR : K.Closed R := fun τ k hk x y he => K.earlier k τ x y fun u hu =>
      he u (mem_filter.mpr ⟨mem_univ _,hu.le.trans (mem_filter.mp hk).2⟩)
    have hne : i ≠ j := fun e => h ((congrArg K.level e).symm.trans hi).le
    rw [K.remove σ w₀ hj ht f,K.remove σ w₀ hj ht (K.refresh σ i f),
      hu.outside hjR,(hR.refresh hu σ i).outside hjR]
    exact ih _ (erase_ssubset hj) (mem_erase.mpr ⟨hne,hs⟩)

theorem mean_refresh (σ : Ω) (hi : K.level i = l)
    (hf : ∀ x y, Earlier K (l+1) x y → f x = f y) :
    (K.law σ).mean f = (K.law σ).mean (K.refresh σ i f) := by
  let w : (∀ i, A i) := fun _ => Classical.ofNonempty
  simpa only [Ordered.eval_all,Ordered.law,Law.mean] using
    eval_refresh σ w hi hf univ (mem_univ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
