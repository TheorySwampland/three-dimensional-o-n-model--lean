module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Indicator

/-! The independent Bernoulli edge field for
continuity/scalar-variance/finite.md, lines 73–88. A history that does
not inspect a block is independent of the event that the block is open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

variable {E : Type*}

def weight [Fintype E] (p : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e, if ω e then p else 1-p

def opened (B : Finset E) : Set (E → Bool) := {ω | ∀ e ∈ B, ω e = true}

variable [Fintype E] [DecidableEq E] {p : ℝ}

def prob (p : ℝ) (A : Set (E → Bool)) : ℝ :=
  ∑ ω, A.indicator (weight p) ω

omit [DecidableEq E] in
theorem weight_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (ω : E → Bool) : 0 ≤ weight p ω :=
  Finset.prod_nonneg fun _ _ => by split <;> first | exact hp.1 | exact sub_nonneg.mpr hp.2

theorem prob_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (A : Set (E → Bool)) : 0 ≤ prob p A :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun ω _ => weight_nonneg hp ω) _

theorem prob_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {A B : Set (E → Bool)} (h : A ⊆ B) :
    prob p A ≤ prob p B := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases ha : ω ∈ A
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h ha)]
  · rw [Set.indicator_of_notMem ha]
    exact Set.indicator_nonneg (fun τ _ => weight_nonneg hp τ) _

theorem prob_opened (p : ℝ) (B : Finset E) : prob p (opened B) = p^B.card := by
  let w (e : E) (b : Bool) := if b then p else if e ∈ B then 0 else 1-p
  have hs (e : E) : (∑ b, w e b) = if e ∈ B then p else 1 := by
    rw [Fintype.sum_bool]
    by_cases he : e ∈ B <;> simp [w, he]
  calc
    _ = ∑ ω : E → Bool, ∏ e, w e (ω e) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ω ∈ opened B
      · rw [Set.indicator_of_mem h]
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases he : e ∈ B
        · simp [w, h e he]
        · simp [w, he]
      · rw [Set.indicator_of_notMem h]
        unfold opened at h
        simp only [Set.mem_ofPred_eq, not_forall] at h
        obtain ⟨e, he, hn⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [w, he, hn])).symm
    _ = _ := by
      rw [← Fintype.prod_sum w]
      simp_rw [hs]
      rw [Finset.prod_ite_mem_eq B (fun _ => p), Finset.prod_const]

theorem prob_univ (p : ℝ) : prob p (Set.univ : Set (E → Bool)) = 1 := by
  simpa [opened] using prob_opened p (∅ : Finset E)

private theorem prob_mul (p : ℝ) (A B : Set (E → Bool)) :
    prob p A * prob p B = ∑ z : (E → Bool) × (E → Bool),
      A.indicator (weight p) z.1 * B.indicator (weight p) z.2 := by
  rw [Fintype.sum_prod_type, prob, prob, Finset.sum_mul_sum]

theorem prob_inter_opened (p : ℝ) (A : Set (E → Bool)) (B : Finset E)
    (h : ∀ ω τ, (∀ e, e ∉ B → ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    prob p (A ∩ opened B) = prob p A * p^B.card := by
  let swap (z : (E → Bool) × (E → Bool)) : (E → Bool) × (E → Bool) :=
    (fun e => if e ∈ B then z.2 e else z.1 e, fun e => if e ∈ B then z.1 e else z.2 e)
  have hinv : Function.Involutive swap := by
    intro z
    ext e <;> by_cases he : e ∈ B <;> simp [swap, he]
  let e := Equiv.ofBijective swap hinv.bijective
  rw [← prob_opened p B, ← mul_one (prob p (A ∩ opened B)),
    ← prob_univ (E := E) p, prob_mul, prob_mul]
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
  have ha : (e z).1 ∈ A ↔ z.1 ∈ A :=
    h _ _ (fun i hi => ite_eq_right hi)
  have hb : (e z).1 ∈ opened B ↔ z.2 ∈ opened B := by
    have he (i) (hi : i ∈ B) : (e z).1 i = z.2 i := ite_eq_left hi
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  have hw : weight p (e z).1 * weight p (e z).2 = weight p z.1 * weight p z.2 := by
    simp only [weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (if (swap z).1 i then p else 1-p) * (if (swap z).2 i then p else 1-p) = _
    by_cases hi : i ∈ B <;> simp [swap, hi, mul_comm]
  by_cases ha' : z.1 ∈ A <;> by_cases hb' : z.2 ∈ opened B <;>
    simp [Set.indicator, ha, hb, ha', hb', hw]

theorem prob_not_opened (p : ℝ) (A : Set (E → Bool)) (B : Finset E)
    (h : ∀ ω τ, (∀ e, e ∉ B → ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    prob p (A \ opened B) = prob p A * (1 - p^B.card) := by
  rw [mul_sub, mul_one, ← prob_inter_opened p A B h, prob, prob, prob, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ opened B <;> simp [Set.indicator, ha, hb]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal
end
end
