module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Direct
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The rows of the replies against columns with their own ends and weights, for the direct
sum of a family of restrictions. slow/triangle.md (1) and (5), positive/pinch.md (5), (6),
positive/insert.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V Z C n τ : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype C] [DecidableEq C]
  [Fintype n] [DecidableEq n] [Fintype τ] [DecidableEq τ] {K m N : ℕ}

/-- The rows of the replies, against columns `a` with the slots `p a`, the ends `e a` and the
weights `c a`. -/
def endRows (step : V × Fin m ≃ Fin K) (θ γ : Fin K → ℝ) (κ : ℕ → Matrix (V × Z) C ℝ)
    (δ : Fin K → Z → C → ℝ) (alive : Fin K × Z → Prop) [DecidablePred alive] (e : n → ℕ) (c : n → ℝ)
    (p : n → C) : Matrix (Fin K × Z) n ℝ := Matrix.of fun q a =>
  if q.1.val < e a ∧ alive q then
    c a * (θ q.1 * (γ q.1 * κ q.1.val ((step.symm q.1).1,q.2) (p a) + δ q.1 q.2 (p a))) else 0

omit [DecidableEq V] in
/-- The rows of the replies in the direct sum of the restrictions. At most `o` restrictions meet
in one entry. -/
theorem endRows_le (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ)
    (hb : ∀ x u, start x u ≤ (step (x,u)).val) (hN : ∀ x u, (step (x,u)).val < start x u + N)
    {θ γ : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : ∀ k, (θ k * γ k)^2 ≤ l / m) (hθ : ∀ k, |θ k| ≤ 2)
    (κ : ℕ → Matrix (V × Z) C ℝ) (δ : Fin K → Z → C → ℝ) (alive : Fin K × Z → Prop)
    [DecidablePred alive] {s : ℕ} (hs : ∀ q, alive q → q.1.val < s) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix (V × Z) C ℝ)
    (hT : ∀ x u z a, (step (x,u)).val < e a → alive (step (x,u),z) →
      T u (x,z) (p a) = κ (start x u) (x,z) (p a))
    (P : τ → Z → C → Prop) {o : ℕ} (ho : ∀ z x, ∀ I : Finset τ, (∀ t ∈ I, P t z x) → #I ≤ o) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : ∑ t, norm 2 (keep (fun (q : Fin K × Z) x => P t q.2 x ∧ alive q)
      (Matrix.of fun q x => δ q.1 q.2 x)) ^ 4 ≤ d^4) :
    norm 4 (direct (fun t (q : Fin K × Z) a => P t q.2 (p a)) (endRows step θ γ κ δ alive e c p)) ≤
      √2 * √(l * phaseMean fun u => direct (fun t (q : V × Z) x => P t q.2 x) (T u)) +
        √(l / m * (N^2 * (o * ∑ j ∈ range s, ∑ q, ∑ x, (κ (j+1) q x - κ j q x)^2))) + 2 * d := by
  classical
  let κ' : ℕ → Matrix (V × (Z × τ)) (n × τ) ℝ := fun k => Matrix.of fun q b =>
    if q.2.2 = b.2 ∧ P b.2 q.2.1 (p b.1) then c b.1 * κ k (q.1,q.2.1) (p b.1) else 0
  let T' : Fin m → Matrix (V × (Z × τ)) (n × τ) ℝ := fun u => Matrix.of fun q b =>
    if q.2.2 = b.2 ∧ P b.2 q.2.1 (p b.1) then c b.1 * T u (q.1,q.2.1) (p b.1) else 0
  let δ' : Matrix (Fin K × (Z × τ)) (n × τ) ℝ := Matrix.of fun q b =>
    if q.2.2 = b.2 ∧ P b.2 q.2.1 (p b.1) then c b.1 * δ q.1 q.2.1 (p b.1) else 0
  let r : Fin K × (Z × τ) ≃ (Fin K × Z) × τ := (Equiv.prodAssoc _ _ _).symm
  let R := (direct (fun t (q : Fin K × Z) a => P t q.2 (p a))
    (endRows step θ γ κ δ alive e c p)).submatrix r id
  have h1 := norm_replies_le step start (w := θ) hl hg κ' (fun b => e b.1)
    (fun q => alive (q.1,q.2.1)) T' (fun x u z b hz ha => by
      simp only [T', κ', of_apply, hT x u z.1 b.1 hz ha]) δ' R fun q b => by
      obtain ⟨k,z,t⟩ := q
      obtain ⟨a,t'⟩ := b
      simp only [R, submatrix_apply, id, r, Equiv.prodAssoc_symm_apply, direct_apply, keep, endRows,
        of_apply, κ', δ']
      by_cases h2 : t = t' <;> by_cases h3 : P t' z (p a) <;> by_cases h4 : k.val < e a ∧ alive (k,z) <;>
        simp only [h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false, mul_zero, add_zero,
          ite_self]
      ring
  have hR : norm 4 R = norm 4 (direct (fun t (q : Fin K × Z) a => P t q.2 (p a))
      (endRows step θ γ κ δ alive e c p)) := Insert.norm_rows r _ 4
  rw [hR] at h1
  have hc' (x : C × τ) : ∑ b : n × τ with (p b.1,b.2) = x, c b.1 ^ 2 ≤ 1 := by
    rw [sum_filter, Fintype.sum_prod_type]
    obtain ⟨x,t⟩ := x
    refine le_trans (le_of_eq ?_) (hc x)
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [Prod.mk.injEq]
    by_cases h2 : p a = x
    · simp [h2]
    · simp [h2]
  have h2 (u : Fin m) : norm 4 (T' u) ≤ norm 4 (direct (fun t (q : V × Z) x => P t q.2 x) (T u)) := by
    have h3 := norm_lift_le (q := 4) (by norm_num) (direct (fun t (q : V × Z) x => P t q.2 x) (T u))
      (fun b : n × τ => c b.1) (fun b => (p b.1,b.2)) hc'
    refine le_trans (le_of_eq ?_) h3
    rw [← Insert.norm_rows (Equiv.prodAssoc V Z τ).symm (Matrix.of _) 4]
    congr 1
    refine Matrix.ext fun q b => ?_
    simp only [T', submatrix_apply, id, Equiv.prodAssoc_symm_apply, of_apply, direct_apply, keep]
    by_cases h4 : q.2.2 = b.2 <;> by_cases h5 : P b.2 q.2.1 (p b.1) <;> simp [h4, h5]
  have h3 : √(l * ((∑ u, norm 4 (T' u) ^ 2) / m)) ≤
      √(l * phaseMean fun u => direct (fun t (q : V × Z) x => P t q.2 x) (T u)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_le_sum fun u _ => pow_le_pow_left₀ (norm_nonneg 4 _) (h2 u) 2) (Nat.cast_nonneg m)) hl)
  have h4 := change_le step start hb hN hl hg κ' (fun b => e b.1) (fun q => alive (q.1,q.2.1))
    (τ := s) fun q hq => (hs _ hq).le
  have lift (f : C → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ a, c a ^ 2 * f (p a) ≤ ∑ x, f x := by
    rw [← sum_fiberwise univ p fun a => c a ^ 2 * f (p a)]
    refine sum_le_sum fun x _ => ?_
    have h5 : ∑ a with p a = x, c a ^ 2 * f (p a) = (∑ a with p a = x, c a ^ 2) * f x := by
      rw [sum_mul]
      exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    rw [h5]
    exact mul_le_of_le_one_left (hf x) (hc x)
  have h5 (j : ℕ) : ∑ q, ∑ b, (κ' (j+1) q b - κ' j q b)^2 ≤
      o * ∑ q, ∑ x, (κ (j+1) q x - κ j q x)^2 := by
    have h6 (x : V) (z : Z) : ∑ t, ∑ b, (κ' (j+1) (x,(z,t)) b - κ' j (x,(z,t)) b)^2 ≤
        o * ∑ y, (κ (j+1) (x,z) y - κ j (x,z) y)^2 := by
      let f : C → ℝ := fun y => (κ (j+1) (x,z) y - κ j (x,z) y)^2
      have h7 (a : n) : ∑ t, ∑ t', (κ' (j+1) (x,(z,t)) (a,t') - κ' j (x,(z,t)) (a,t'))^2 ≤
          o * (c a ^ 2 * f (p a)) := by
        have h8 (t t' : τ) : (κ' (j+1) (x,(z,t)) (a,t') - κ' j (x,(z,t)) (a,t'))^2 =
            if t = t' then (if P t z (p a) then c a ^ 2 * f (p a) else 0) else 0 := by
          simp only [κ', of_apply, f]
          by_cases h9 : t = t'
          · subst h9
            by_cases h10 : P t z (p a)
            · simp only [h10, and_self, ite_true]; ring
            · simp [h10]
          · simp [h9]
        simp only [h8, sum_ite_eq, mem_univ, ite_true]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho z (p a) _ fun t ht =>
          (mem_filter.mp ht).2)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h8 : ∑ t, ∑ b, (κ' (j+1) (x,(z,t)) b - κ' j (x,(z,t)) b)^2 =
          ∑ a, ∑ t, ∑ t', (κ' (j+1) (x,(z,t)) (a,t') - κ' j (x,(z,t)) (a,t'))^2 := by
        simp only [Fintype.sum_prod_type]
        exact sum_comm
      rw [h8]
      refine (sum_le_sum fun a _ => h7 a).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (lift f fun y => sq_nonneg _) (Nat.cast_nonneg o)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_le_sum fun z _ => h6 x z
  have h6 := Real.le_sqrt_of_sq_le (h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun j _ => h5 j).trans_eq (mul_sum _ _ _).symm) (sq_nonneg _))
      (div_nonneg hl (Nat.cast_nonneg m))))
  let D : Matrix (Fin K × Z) n ℝ := Matrix.of fun q a => if q.1.val < e a ∧ alive q then
    c a * (θ q.1 * δ q.1 q.2 (p a)) else 0
  have h7 : norm 4 (Matrix.of fun (q : Fin K × (Z × τ)) (b : n × τ) =>
      if q.1.val < e b.1 ∧ alive (q.1,q.2.1) then θ q.1 * δ' q b else 0) =
      norm 4 (direct (fun t (q : Fin K × Z) a => P t q.2 (p a)) D) := by
    rw [← Insert.norm_rows r (direct _ D) 4]
    congr 1
    refine Matrix.ext fun q b => ?_
    obtain ⟨k,z,t⟩ := q
    obtain ⟨a,t'⟩ := b
    simp only [submatrix_apply, id, r, Equiv.prodAssoc_symm_apply, direct_apply, keep, D, of_apply, δ']
    by_cases h2 : t = t' <;> by_cases h3 : P t' z (p a) <;> by_cases h4 : k.val < e a ∧ alive (k,z) <;>
      simp only [h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false, mul_zero, ite_self]
    ring
  have h8 (t : τ) : norm 2 (keep (fun (q : Fin K × Z) a => P t q.2 (p a)) D) ≤
      2 * norm 2 (keep (fun (q : Fin K × Z) x => P t q.2 x ∧ alive q)
        (Matrix.of fun q x => δ q.1 q.2 x)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_two (norm_nonneg 2 _)) ?_
    rw [mul_pow, norm_two_sq, norm_two_sq, mul_sum]
    refine sum_le_sum fun q _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lift (fun x => keep (fun (q : Fin K × Z) x =>
      P t q.2 x ∧ alive q) (Matrix.of fun q x => δ q.1 q.2 x) q x ^ 2) fun x => sq_nonneg _)
        (by norm_num : (0:ℝ) ≤ 2^2))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h9 : θ q.1 ^ 2 ≤ 2^2 := sq_le_sq' (abs_le.mp (hθ q.1)).1 (abs_le.mp (hθ q.1)).2
    have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg (c a * δ q.1 q.2 (p a)))
    have h11 := sq_nonneg (c a * δ q.1 q.2 (p a))
    simp only [keep, D, of_apply]
    by_cases h2 : P t q.2 (p a) <;> by_cases h3 : q.1.val < e a <;> by_cases h4 : alive q <;>
      simp only [h2, h3, h4, and_self, and_true, and_false, ite_true, ite_false] <;>
        nlinarith
  have h9 : norm 4 (direct (fun t (q : Fin K × Z) a => P t q.2 (p a)) D) ≤ 2 * d := by
    refine direct_le_two (by positivity) ?_
    refine (sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg 2 _) (h8 t) 4).trans ?_
    simp only [mul_pow]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  rw [h7] at h1
  exact h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 2)) h6) h9)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
