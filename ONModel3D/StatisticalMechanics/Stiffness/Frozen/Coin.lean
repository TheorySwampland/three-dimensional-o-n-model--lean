module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-! Independent open edges with a separate probability on each edge.
A history that does not inspect a block is independent of the event that the
block is open, continuity/scalar-variance/projection.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal (opened)

variable {E : Type*} [Fintype E] {p : E → ℝ}

/-- The probability of one table of open edges. -/
def coin (p : E → ℝ) (ω : E → Bool) : ℝ := ∏ e, if ω e then p e else 1 - p e

/-- The probability of an event of open edges. -/
def prob [DecidableEq E] (p : E → ℝ) (A : Set (E → Bool)) : ℝ := ∑ ω, A.indicator (coin p) ω

theorem coin_nonneg (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (ω : E → Bool) : 0 ≤ coin p ω :=
  Finset.prod_nonneg fun e _ => by
    split
    · exact (hp e).1
    · exact sub_nonneg.mpr (hp e).2

variable [DecidableEq E]

theorem prob_nonneg (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A : Set (E → Bool)) : 0 ≤ prob p A :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun ω _ => coin_nonneg hp ω) _

theorem prob_mono (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) {A B : Set (E → Bool)} (h : A ⊆ B) :
    prob p A ≤ prob p B :=
  Finset.sum_le_sum fun ω _ =>
    Set.indicator_le_indicator_of_subset h (fun τ => coin_nonneg hp τ) ω

theorem prob_opened (p : E → ℝ) (B : Finset E) : prob p (opened B) = ∏ e ∈ B, p e := by
  let w (e : E) (b : Bool) := if b then p e else if e ∈ B then 0 else 1 - p e
  have hs (e : E) : (∑ b, w e b) = if e ∈ B then p e else 1 := by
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
      rw [Finset.prod_ite_mem_eq B p]

theorem prob_univ (p : E → ℝ) : prob p (Set.univ : Set (E → Bool)) = 1 := by
  simpa [opened] using prob_opened p (∅ : Finset E)

private theorem prob_mul (p : E → ℝ) (A B : Set (E → Bool)) :
    prob p A * prob p B = ∑ z : (E → Bool) × (E → Bool),
      A.indicator (coin p) z.1 * B.indicator (coin p) z.2 := by
  rw [Fintype.sum_prod_type, prob, prob, Finset.sum_mul_sum]

theorem prob_inter_opened (p : E → ℝ) (A : Set (E → Bool)) (B : Finset E)
    (h : ∀ ω τ, (∀ e, e ∉ B → ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    prob p (A ∩ opened B) = prob p A * ∏ e ∈ B, p e := by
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
  have hw : coin p (e z).1 * coin p (e z).2 = coin p z.1 * coin p z.2 := by
    simp only [coin, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (if (swap z).1 i then p i else 1 - p i) * (if (swap z).2 i then p i else 1 - p i) = _
    by_cases hi : i ∈ B <;> simp [swap, hi, mul_comm]
  by_cases ha' : z.1 ∈ A <;> by_cases hb' : z.2 ∈ opened B <;>
    simp [Set.indicator, ha, hb, ha', hb', hw]

theorem prob_not_opened (p : E → ℝ) (A : Set (E → Bool)) (B : Finset E)
    (h : ∀ ω τ, (∀ e, e ∉ B → ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    prob p (A \ opened B) = prob p A * (1 - ∏ e ∈ B, p e) := by
  rw [mul_sub, mul_one, ← prob_inter_opened p A B h, prob, prob, prob, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ opened B <;> simp [Set.indicator, ha, hb]

theorem prob_biUnion {ι : Type*} (p : E → ℝ) (D : Finset ι) (H : ι → Set (E → Bool))
    (hd : (D : Set ι).PairwiseDisjoint H) :
    prob p (⋃ i ∈ D, H i) = ∑ i ∈ D, prob p (H i) := by
  simp only [prob, Finset.indicator_biUnion_apply D H hd]
  exact Finset.sum_comm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
