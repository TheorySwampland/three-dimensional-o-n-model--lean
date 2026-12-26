module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Price
public import Mathlib.Tactic.Ring

/-! One-label induction for unshared and shared translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

variable {R : Rule ι α} {b r : ℝ}

variable {κ : Type} [DecidableEq κ] {T : Finset κ} {J : κ → Finset ι}
  {X : κ → (ι → α) → ℝ} {H : κ → ℝ} {a c : κ}

theorem Bound.single (h : Bound R s z (insert a T) J) (hi : i ∉ s) (ha : a ∉ T)
    (h₁ : i ∈ J a) (hT : ∀ d ∈ T, i ∉ J d) : Bound R (insert i s) z (insert a T) J := by
  intro X H hX
  have hf := hX a (mem_insert_self _ _)
  have hh (d) (hd : d ∈ T) := hX d (mem_insert_of_mem hd)
  have ht (y x) : ∏ d ∈ T, X d (update y i x) = ∏ d ∈ T, X d y :=
    prod_congr rfl fun d hd => (hh d hd).stable i (hT d hd) y x
  have hv := h.adjoin (X := X) (H := H) ha (hf.contract hi h₁ (R.own i))
    fun d hd => (hh d hd).mono (subset_insert _ _)
  simp only [prod_insert ha]
  rw [one_step (K := fun y => ∏ d ∈ T, X d y) hi ht]
  refine hv.trans ((le_mul_of_one_le_left ?_ (R.one i)).trans_eq ?_)
  · exact (abs_nonneg _).trans hv
  · unfold price
    rw [prod_insert hi]
    ring

theorem Bound.shared [DecidableEq α] (h : Bound R s z (insert a (insert c T)) J) (hi : i ∉ s)
    (ha : a ∉ insert c T) (hc : c ∉ T) (h₁ : i ∈ J a) (h₂ : i ∈ J c)
    (hT : ∀ d ∈ T, i ∉ J d) {P : α → α → ℝ} (hp : Split R i P) :
    Bound R (insert i s) z (insert a (insert c T)) J := by
  intro X H hX
  have hf := hX a (mem_insert_self _ _)
  have hg := hX c (mem_insert_of_mem (mem_insert_self _ _))
  have hh (d) (hd : d ∈ T) := hX d (mem_insert_of_mem (mem_insert_of_mem hd))
  have ht (y x) : ∏ d ∈ T, X d (update y i x) = ∏ d ∈ T, X d y :=
    prod_congr rfl fun d hd => (hh d hd).stable i (hT d hd) y x
  have hu (d) (hd : d ∈ T) := (hh d hd).mono (subset_insert i _)
  let L := price R s * (H a * R.gain i * (H c * ∏ d ∈ T, H d))
  have hl : 0 ≤ L := mul_nonneg (price_nonneg _ _) (mul_nonneg (mul_nonneg hf.pos (R.nonneg i))
    (mul_nonneg hg.pos (prod_nonneg fun d hd => (hh d hd).pos)))
  simp only [prod_insert ha,prod_insert hc]
  simp_rw [← mul_assoc (X a _) (X c _)]
  refine (hp.two_le (K := fun y => ∏ d ∈ T, X d y) hi ht hl ?_ ?_).trans_eq ?_
  · intro x hx
    exact h.two ha hc (hf.contract hi h₁ (hp.cancel x hx)) (hg.set hi h₂ hx) hu
  · intro x hx y hy
    refine (h.two ha hc (hf.set hi h₁ hy) (hg.contract hi h₂ (hp.cancel x hx)) hu).trans_eq ?_
    unfold L
    ring
  · unfold L price
    rw [prod_insert hi]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end
