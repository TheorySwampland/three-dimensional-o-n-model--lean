module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Refresh

/-! The restart may add many hidden rows. Agreement on the initial marginal
and on every later resampling determines the full projected law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset
open Growth (Earlier mean_refresh)
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I I' Ω Ω' : Type} {A : I → Type} {A' : I' → Type}
    [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [Fintype I'] [∀ i, Fintype (A' i)] [∀ i, Nonempty (A' i)]
    {K : Ordered I A Ω} {K' : Ordered I' A' Ω'} {σ : Ω} {τ : Ω'}
    {r : (∀ i, A' i) → (∀ i, A i)} {k : ℕ}

structure Relates (K : Ordered I A Ω) (K' : Ordered I' A' Ω') (σ : Ω) (τ : Ω')
    (r : (∀ i, A' i) → (∀ i, A i)) (k : ℕ) : Prop where
  start : ∀ f : (∀ i, A i) → ℝ, (∀ x y, Earlier K 1 x y → f x = f y) →
    (K'.law τ).mean (f ∘ r) = (K.law σ).mean f
  past : ∀ n x y, Earlier K' (k+n+1) x y → Earlier K (n+1) (r x) (r y)
  row : ∀ i, 0 < K.level i → ∃ j, K'.level j = k+K.level i ∧
    ∀ f, K'.refresh τ j (f ∘ r) = K.refresh σ i f ∘ r

namespace Relates

omit [Fintype I] [∀ i, Nonempty (A i)] in
private theorem shrink {i : I} {S : Finset I} {f : (∀ i, A i) → ℝ}
    (hu : ∀ j, K.level j < K.level i → j ∈ S) (hs : Ordered.Uses S f) (σ : Ω) :
    Ordered.Uses (S.erase i) (K.refresh σ i f) := by
  intro x y he
  have hk := K.earlier i σ x y fun j hj =>
    he j (mem_erase.mpr ⟨ne_of_apply_ne K.level hj.ne,hu _ hj⟩)
  rw [Ordered.refresh,Ordered.refresh,hk]
  refine congrArg (K.kernel i σ y).mean (funext fun z => hs _ _ ?_)
  intro j hj
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  rw [Function.update_of_ne h,Function.update_of_ne h,he j (mem_erase.mpr ⟨h,hj⟩)]

private theorem compare (h : Relates K K' σ τ r k)
    (f : (∀ i, A i) → ℝ) (S : Finset I)
    (hc : ∀ i ∈ S, ∀ j, K.level j < K.level i → j ∈ S)
    (hs : Ordered.Uses S f) :
    (K'.law τ).mean (f ∘ r) = (K.law σ).mean f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hz : ∀ j ∈ S, K.level j < 1
    · exact h.start f fun x y he => hs x y fun j hj => he j (hz j hj)
    push Not at hz
    obtain ⟨j,hj,hj'⟩ := hz
    obtain ⟨i,hi,hm⟩ := exists_max_image S K.level ⟨j,hj⟩
    obtain ⟨u,hu,hr⟩ := h.row i (hj'.trans (hm _ hj))
    have he : ∀ x y, Earlier K (K.level i+1) x y → f x = f y :=
      fun x y hx => hs x y fun v hv => hx v (Nat.lt_succ_of_le (hm _ hv))
    have ht : ∀ x y, Earlier K' (k+K.level i+1) x y → (f ∘ r) x = (f ∘ r) y :=
      fun x y hx => he _ _ (h.past _ x y hx)
    rw [mean_refresh τ hu ht,hr,mean_refresh σ (i := i) rfl he]
    refine ih _ (erase_ssubset hi) _ ?_ (shrink (hc i hi) hs σ)
    intro z hz v hv
    have h₁ := (mem_erase.mp hz).2
    exact mem_erase.mpr ⟨ne_of_apply_ne K.level (hv.trans_le (hm z h₁)).ne,hc z h₁ v hv⟩

theorem mean (h : Relates K K' σ τ r k) (f : (∀ i, A i) → ℝ) :
    (K'.law τ).mean (f ∘ r) = (K.law σ).mean f :=
  h.compare f univ (fun _ _ _ _ => mem_univ _) (fun _ _ he =>
    congrArg f (funext fun i => he i (mem_univ _)))

end Relates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
