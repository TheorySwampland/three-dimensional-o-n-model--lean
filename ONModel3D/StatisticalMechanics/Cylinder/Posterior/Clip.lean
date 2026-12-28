module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Sparse

/-! Restrict the sparse amplitude test to an injective local chart on the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {I T : Type} [Fintype I] [AddCommGroup T] [Fintype T]
  {β h : ℝ} {p : Site →+ T}

open Stiffness.Frozen (IsSparse sparseRate sparseRate_pos)
open PhaseDiagram.Sign (height)
variable {δ ε : ℝ} {B : Finset Site} {f : Site → T}

def clipped (v : Spin N) (δ : ℝ) (f : Site → T) (B : Finset Site) (σ : T → Spin N) (x : Site) :=
  if x ∈ B then amplitude v σ (f x) else δ

theorem sparse (N : ℕ+) (β : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Spin N) {T : Type} [AddCommGroup T] [Fintype T]
      (p : Site →+ T) {h : ℝ}, |h| ≤ 1 → ∀ {B : Finset Site} {f : Site → T},
      Set.InjOn f B → IsSparse (Ghost.law N β p h) (clipped v δ f B) δ ε := by
  have ha := expense_pos β 1
  obtain ⟨δ,hδ,hcut⟩ := Stiffness.Frozen.exists_cutoff N (div_pos hε ha)
  refine ⟨δ,hδ,?_⟩
  intro v T _ _ p h hh B f hf J
  by_cases hj : J ⊆ B
  · let j : ↥J ↪ T := ⟨fun x => f x.val,
      fun x y he => Subtype.ext (hf (hj x.property) (hj y.property) he)⟩
    have he : expense β h ≤ expense β 1 := by
      rw [expense, expense, abs_one]
      exact Real.exp_le_exp.mpr (by linarith)
    have hs := sparse_at j v hδ (hcut v) β h p
    rw [Fintype.card_coe] at hs
    refine le_trans (measureReal_mono ?_) (hs.trans (pow_le_pow_left₀
      (mul_nonneg (expense_pos β h).le (div_nonneg hε.le ha.le)) ?_ J.card))
    · intro σ hσ i
      simpa only [clipped, ite_eq_left (hj i.property)] using! hσ i.val i.property
    refine (mul_le_mul_of_nonneg_right he (div_nonneg hε.le ha.le)).trans_eq ?_
    exact mul_div_cancel₀ _ ha.ne'
  obtain ⟨x,hx,hb⟩ := Finset.not_subset.mp hj
  have hz : {σ | ∀ i ∈ J, clipped v δ f B σ i < δ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ hσ => ?_
    simpa only [clipped, ite_eq_right hb, lt_self_iff_false] using hσ x hx
  rw [hz,measureReal_empty]
  exact pow_nonneg hε.le _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
