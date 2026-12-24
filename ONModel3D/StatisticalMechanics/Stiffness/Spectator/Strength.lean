module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Double

/-! Factors on the couplings multiply the weight of a loop once for every passage.
The flow through a table is at most the number of passages of its support, and
a loop with nonzero flow crosses the edges where the table is not a gradient -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {I E : Type} {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

/-- The product of a factor over the edges of a loop. -/
def passage (f : E → ℝ) (l : Ring I E) : ℝ :=
  ∏ i, (Sum.elim f 1 : E ⊕ I → ℝ) (l.2 i).1

theorem ringWeight_mul {f : E → ℝ} (hf : ∀ e, 0 ≤ f e) (l : Ring I E) :
    ringWeight u v (Sum.elim (fun e => J e * f e) h) 0 l =
      ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (passage f l) := by
  have h0 (k : E ⊕ I) : 0 ≤ (Sum.elim f 1 : E ⊕ I → ℝ) k := by
    cases k with
    | inl e => exact hf e
    | inr i => exact zero_le_one
  have hp : ∏ i, dart (Sum.elim (fun e => J e * f e) h : E ⊕ I → ℝ) 0 (l.2 i) =
      (∏ i, dart (Sum.elim J h) 0 (l.2 i)) * ENNReal.ofReal (passage f l) := by
    rw [passage, ENNReal.ofReal_prod_of_nonneg fun i _ => h0 _, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dart, share]
    cases (l.2 i).1 with
    | inl e =>
      simp only [Sum.elim_inl]
      rw [ENNReal.ofReal_mul' (hf e)]
      ring
    | inr x => simp
  rw [ringWeight, ringWeight, loopWeight, loopWeight, hp]
  split_ifs
  · ring
  · rw [zero_mul]

theorem one_le_passage {f : E → ℝ} (hf : ∀ e, 1 ≤ f e) (l : Ring I E) : 1 ≤ passage f l := by
  refine Finset.one_le_prod₀ fun i _ => ?_
  cases (l.2 i).1 with
  | inl e => exact hf e
  | inr x => exact le_rfl

theorem le_passage {f : E → ℝ} (hf : ∀ e, 1 ≤ f e) {l : Ring I E} {i : Fin (l.1 + 1)} {e : E}
    (he : (l.2 i).1 = .inl e) : f e ≤ passage f l := by
  have h1 (k : E ⊕ I) : 1 ≤ (Sum.elim f 1 : E ⊕ I → ℝ) k := by
    cases k with
    | inl e => exact hf e
    | inr i => exact le_rfl
  rw [passage, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf e))
    (Finset.one_le_prod₀ fun _ _ => h1 _)

open scoped Classical in
/-- The number of passages of a set of edges. -/
def passes (S : Finset E) (l : Ring I E) : ℝ :=
  ∑ i, (Sum.elim (fun e => if e ∈ S then 1 else 0) 0 : E ⊕ I → ℝ) (l.2 i).1

theorem abs_flux_le {S : Finset E} (h0 : ∀ e, e ∉ S → α e = 0) {A : ℝ} (h1 : ∀ e, |α e| ≤ A)
    (l : Ring I E) : |flux α l| ≤ A * passes S l := by
  classical
  rw [flux, ringSum, loopSum, passes, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h2 (d : (E ⊕ I) × Bool) : |orient (Sum.elim α 0 : E ⊕ I → ℝ) d| =
      |(Sum.elim α 0 : E ⊕ I → ℝ) d.1| := by
    rcases d with ⟨k,b⟩
    cases b <;> simp [orient]
  rw [h2]
  cases (l.2 i).1 with
  | inl e =>
    by_cases he : e ∈ S
    · simpa [he] using h1 e
    · simp [he, h0 e he]
  | inr x => simp

theorem passes_nonneg (S : Finset E) (l : Ring I E) : 0 ≤ passes S l := by
  classical
  refine Finset.sum_nonneg fun i _ => ?_
  cases (l.2 i).1 with
  | inl e =>
    simp only [Sum.elim_inl]
    split_ifs <;> simp
  | inr x => simp

open scoped Classical in
theorem passage_exp (S : Finset E) (θ : ℝ) (l : Ring I E) :
    passage (fun e => if e ∈ S then Real.exp θ else 1) l = Real.exp (θ * passes S l) := by
  rw [passage, passes, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases (l.2 i).1 with
  | inl e =>
    simp only [Sum.elim_inl]
    split_ifs <;> simp
  | inr x => simp

variable [DecidableEq I]

/-- A loop avoiding the additional site has no flow through a gradient. A loop
with a nonzero flow therefore passes one of the remaining edges. -/
theorem exists_crossing {S : Finset E} {φ : I → ℝ} (hφ : ∀ e, e ∉ S → α e = φ (v e) - φ (u e))
    {l : Ring I E} (hl : IsClosed (source (head u) (tail v)) (target (head u) (tail v)) l.2)
    (hn : ringVisits u v l none = 0) (hf : flux α l ≠ 0) :
    ∃ i e, (l.2 i).1 = .inl e ∧ e ∈ S := by
  rcases l with ⟨n,d⟩
  by_contra hc
  have hs (i : Fin (n + 1)) : source (head u) (tail v) (d i) ≠ none := by
    intro hs
    change (∑ i, unit (source (head u) (tail v) (d i))) none = 0 at hn
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff] at hn
    simpa [hs, unit] using hn i (Finset.mem_univ i)
  have ht (i : Fin (n + 1)) : target (head u) (tail v) (d i) ≠ none := by
    rw [hl i]
    exact hs _
  let g (o : Option I) : ℝ := o.elim 0 φ
  have ho (i : Fin (n + 1)) : orient (Sum.elim α 0 : E ⊕ I → ℝ) (d i) =
      g (source (head u) (tail v) (d i)) - g (source (head u) (tail v) (d (i + 1))) := by
    rw [← hl i]
    have h1 := hs i
    have h2 := ht i
    have h3 (e : E) (he : (d i).1 = .inl e) : α e = φ (v e) - φ (u e) :=
      hφ e fun hS => hc ⟨i,e,he,hS⟩
    change orient (Sum.elim α 0 : E ⊕ I → ℝ) (d i) = g (source (head u) (tail v) (d i)) -
      g (target (head u) (tail v) (d i))
    revert h1 h2 h3
    rcases d i with ⟨k,b⟩
    intro h1 h2 h3
    cases k with
    | inl e =>
      have h4 := h3 e rfl
      cases b <;> simp [orient, source, target, head, tail, g, h4]
    | inr x => cases b <;> simp [source, target, head, tail] at h1 h2
  refine hf ?_
  change ∑ i, orient (Sum.elim α 0 : E ⊕ I → ℝ) (d i) = 0
  simp only [ho, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1)))
    fun i => g (source (head u) (tail v) (d i))).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
