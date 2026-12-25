module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Bound
import Mathlib.Algebra.Order.Star.Real

/-! The drifts of the frozen second and third cumulants and the square functions of their
martingales, in terms of the cumulants frozen at the phases, for any restriction of the slots.
slow/triangle.md (3), (4), positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}

/-- A path whose replies are the next cumulants at the observed site times a small gain, plus the
replies `δ` to the drift. The phases have at most `N` steps. -/
structure Observed (F : Flow V K) (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ)
    (γ : Fin K → ℝ) (δ₁ : Fin K → V → ℝ) (δ₂ : Fin K → V → V → ℝ) (l : ℝ) (N : ℕ) : Prop where
  sweep : Sweep step start
  short : ∀ x u, (step (x,u)).val < start x u + N
  nonneg : 0 ≤ l
  gain : ∀ k, (F.θ k * γ k)^2 ≤ l / m
  strength : ∀ k, |F.θ k| ≤ 2
  first : ∀ k x, F.first k x = γ k * F.two k.val (step.symm k).1 x + δ₁ k x
  second : ∀ k x y, F.second k x y = γ k * F.three k.val (step.symm k).1 x y + δ₂ k x y

/-- The mean over the phases of the squares of the norms of frozen tables. -/
def phaseMean {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (T : Fin m → Matrix R C ℝ) : ℝ :=
  (∑ u, norm 4 (T u) ^ 2) / m

open scoped Classical in
/-- The restriction of a matrix to a set of entries. -/
def keep {R C : Type} (P : R → C → Prop) (M : Matrix R C ℝ) : Matrix R C ℝ :=
  Matrix.of fun x c => if P x c then M x c else 0

/-- The square sum of the steps of the second cumulants. -/
def moveTwo (F : Flow V K) : ℝ := ∑ j ∈ range F.τ, ∑ x, ∑ y, (F.two (j+1) x y - F.two j x y)^2

/-- The square sum of the steps of the third cumulants. -/
def moveThree (F : Flow V K) : ℝ :=
  ∑ j ∈ range F.τ, ∑ x, ∑ y, ∑ z, (F.three (j+1) x y z - F.three j x y z)^2

variable {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {γ : Fin K → ℝ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ} {s : V → ℕ}

omit [DecidableEq V] in
/-- The rows of replies with any restriction of the slots. -/
theorem rows_general {Z C : Type} [Fintype Z] [Fintype C] [DecidableEq C]
    (hb : ∀ x u, start x u ≤ (step (x,u)).val) (hN : ∀ x u, (step (x,u)).val < start x u + N)
    {θ : Fin K → ℝ} (hl : 0 ≤ l) (hg : ∀ k, (θ k * γ k)^2 ≤ l / m) (hθ : ∀ k, |θ k| ≤ 2)
    (κ : ℕ → Matrix (V × Z) C ℝ) (stop : C → ℕ) (alive : Fin K × Z → Prop) {τ : ℕ}
    (hτ : ∀ p, alive p → p.1.val < τ) (T : Fin m → Matrix (V × Z) C ℝ)
    (hT : ∀ x u z c, (step (x,u)).val < stop c → alive (step (x,u),z) →
      T u (x,z) c = κ (start x u) (x,z) c) (P : Z → C → Prop) (δ : Fin K → Z → C → ℝ) :
    norm 4 (keep (fun (p : Fin K × Z) c => P p.2 c ∧ p.1.val < stop c ∧ alive p)
      (Matrix.of fun p c => θ p.1 * (γ p.1 * κ p.1.val ((step.symm p.1).1,p.2) c + δ p.1 p.2 c))) ≤
      √2 * √(l * phaseMean fun u => keep (fun q c => P q.2 c) (T u)) +
        √(l / m * (N^2 * ∑ j ∈ range τ, ∑ q, ∑ c, (κ (j+1) q c - κ j q c)^2)) +
          2 * norm 2 (keep (fun (p : Fin K × Z) c => P p.2 c ∧ p.1.val < stop c ∧ alive p)
            (Matrix.of fun p c => δ p.1 p.2 c)) := by
  classical
  let κ' : ℕ → Matrix (V × Z) C ℝ := fun k => keep (fun q c => P q.2 c) (κ k)
  let δ' : Matrix (Fin K × Z) C ℝ := Matrix.of fun p c => if P p.2 c then δ p.1 p.2 c else 0
  have h1 := norm_replies_le step start (w := θ) hl hg κ' stop alive
    (fun u => keep (fun q c => P q.2 c) (T u)) (fun x u z c hc ha => by
      simp only [κ', keep, of_apply, hT x u z c hc ha]) δ'
    (keep (fun (p : Fin K × Z) c => P p.2 c ∧ p.1.val < stop c ∧ alive p)
      (Matrix.of fun p c => θ p.1 * (γ p.1 * κ p.1.val ((step.symm p.1).1,p.2) c + δ p.1 p.2 c)))
    (fun p c => by
      simp only [keep, κ', δ', of_apply]
      by_cases h2 : P p.2 c <;> by_cases h3 : p.1.val < stop c ∧ alive p <;>
        simp [h2, h3])
  have h2 := change_le step start hb hN hl hg κ' stop alive (τ := τ) fun p hp => (hτ p hp).le
  have h3 : ∑ j ∈ range τ, ∑ q, ∑ c, (κ' (j+1) q c - κ' j q c)^2 ≤
      ∑ j ∈ range τ, ∑ q, ∑ c, (κ (j+1) q c - κ j q c)^2 :=
    sum_le_sum fun j _ => sum_le_sum fun q _ => sum_le_sum fun c _ => by
      simp only [κ', keep, of_apply]
      split_ifs
      · exact le_rfl
      · rw [sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  have h4 := Real.le_sqrt_of_sq_le (h2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 (by positivity)) (div_nonneg hl (Nat.cast_nonneg m))))
  have h5 : norm 2 (Matrix.of fun (p : Fin K × Z) c => if p.1.val < stop c ∧ alive p then
      θ p.1 * δ' p c else 0) ≤ 2 * norm 2 (keep (fun (p : Fin K × Z) c =>
        P p.2 c ∧ p.1.val < stop c ∧ alive p) (Matrix.of fun p c => δ p.1 p.2 c)) := by
    have h6 := Schatten.norm_smul (p := 2) (by norm_num) 2 (keep (fun (p : Fin K × Z) c =>
      P p.2 c ∧ p.1.val < stop c ∧ alive p) (Matrix.of fun p c => δ p.1 p.2 c))
    rw [abs_two] at h6
    rw [← h6]
    refine norm_two_le fun p c => ?_
    simp only [δ', keep, of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h7 : P p.2 c <;> by_cases h8 : p.1.val < stop c ∧ alive p
    · simp only [h7, h8, and_self, ite_true, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_right (hθ _) (abs_nonneg _)
    · simp only [h7, h8, and_false, ite_false, abs_zero, mul_zero, le_refl]
    · simp only [h7, h8, false_and, ite_false, mul_zero, ite_self, abs_zero, le_refl]
    · simp only [h7, h8, false_and, ite_false, mul_zero, abs_zero, le_refl]
  exact h1.trans (add_le_add (add_le_add le_rfl h4) ((norm_four_le_two _).trans h5))

/-- The same path up to an earlier time. -/
def Flow.cut (F : Flow V K) (t : ℕ) (ht : t ≤ F.τ) : Flow V K :=
  { F with
    τ := t
    τ_le := ht.trans F.τ_le
    two_succ := fun k hk => F.two_succ k (hk.trans_le ht)
    three_succ := fun k hk => F.three_succ k (hk.trans_le ht) }

/-- The rows of the first replies, with the columns restricted, in terms of the cumulants frozen
at most one step before the end. -/
theorem rowOne_before {t : ℕ} (ht : t ≤ F.τ) (ht' : F.τ ≤ t + 1)
    (h : Observed F step start γ δ₁ δ₂ l N)
    (hs : ∀ x u y, (step (x,u)).val < s y → start x u ≤ start y u) (P : V → Prop) :
    norm 4 (keep (fun _ x => P x) (F.rowOne s)) ≤
      √2 * √(l * phaseMean fun u => keep (fun _ y => P y) ((F.cut t ht).frozenTwo fun x => start x u)) +
        √(l / m * (N^2 * moveTwo F)) + 2 * norm 2 (keep (fun k x => P x ∧ k.val < s x ∧
          k.val < F.τ) (Matrix.of δ₁)) := by
  have h1 := rows_general (Z := Unit) (C := V) h.sweep.before h.short h.nonneg h.gain h.strength
    (fun k => Matrix.of fun q c => F.two k q.1 c) s (fun p => p.1.val < F.τ) (τ := F.τ)
    (fun _ hp => hp) (fun u => ((F.cut t ht).frozenTwo fun x => start x u).submatrix Prod.fst id)
    (fun x u z c hc ha => by
      have h2 := hs x u c hc
      have h3 := h.sweep.before x u
      have h4 : min (min (start x u) (start c u)) t = start x u := by
        have h5 : (step (x,u)).val < F.τ := ha
        omega
      simp only [Flow.frozenTwo, Flow.cut, submatrix_apply, of_apply, id, h4]) (fun _ c => P c)
    fun k _ c => δ₁ k c
  have e1 := Insert.norm_rows (Equiv.prodPUnit (Fin K)) (keep (fun _ x => P x) (F.rowOne s)) 4
  have e2 (u : Fin m) := Insert.norm_rows (Equiv.prodPUnit V)
    (keep (fun _ y => P y) ((F.cut t ht).frozenTwo fun x => start x u)) 4
  have e3 := Insert.norm_rows (Equiv.prodPUnit (Fin K)) (keep (fun (k : Fin K) x =>
    P x ∧ k.val < s x ∧ k.val < F.τ) (Matrix.of δ₁)) 2
  have e4 : keep (fun (p : Fin K × Unit) c => P c ∧ p.1.val < s c ∧ p.1.val < F.τ)
      (Matrix.of fun p c => F.θ p.1 * (γ p.1 * F.two p.1.val (step.symm p.1).1 c + δ₁ p.1 c)) =
      (keep (fun _ x => P x) (F.rowOne s)).submatrix (Equiv.prodPUnit (Fin K)) id := by
    refine Matrix.ext fun p c => ?_
    simp only [keep, of_apply, submatrix_apply, Flow.rowOne, Flow.on, Equiv.prodPUnit_apply, id,
      h.first]
    by_cases h2 : P c <;> by_cases h3 : p.1.val < s c ∧ p.1.val < F.τ <;> simp [h2, h3]
  simp only [of_apply] at h1
  rw [e4, e1] at h1
  refine h1.trans (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (le_of_eq ?_))
  · simp only [phaseMean, ← e2]
    rfl
  · simp only [moveTwo, Fintype.sum_prod_type, univ_unique, sum_singleton]
  · rw [← e3]; rfl

/-- The rows of the first replies, with the columns restricted. -/
theorem rowOne_le (h : Observed F step start γ δ₁ δ₂ l N)
    (hs : ∀ x u y, (step (x,u)).val < s y → start x u ≤ start y u) (P : V → Prop) :
    norm 4 (keep (fun _ x => P x) (F.rowOne s)) ≤
      √2 * √(l * phaseMean fun u => keep (fun _ y => P y) (F.frozenTwo fun x => start x u)) +
        √(l / m * (N^2 * moveTwo F)) + 2 * norm 2 (keep (fun k x => P x ∧ k.val < s x ∧
          k.val < F.τ) (Matrix.of δ₁)) := rowOne_before le_rfl (Nat.le_succ _) h hs P

/-- The rows of the second replies against both slots, in terms of the cumulants frozen at most
one step before the end. -/
theorem rowTwo_before {t : ℕ} (ht : t ≤ F.τ) (ht' : F.τ ≤ t + 1)
    (h : Observed F step start γ δ₁ δ₂ l N)
    (hs : ∀ x u y, (step (x,u)).val < s y → start x u ≤ start y u) (P : V × V → Prop) :
    norm 4 (keep (fun _ c => P c) (F.rowTwo s)) ≤
      √2 * √(l * phaseMean fun u => keep (fun _ c => P c) ((F.cut t ht).frozenThree fun x => start x u)) +
        √(l / m * (N^2 * moveThree F)) + 2 * norm 2 (keep (fun (k : Fin K) (c : V × V) => P c ∧
          k.val < min (s c.1) (s c.2) ∧ k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2)) := by
  have h1 := rows_general (Z := Unit) (C := V × V) h.sweep.before h.short h.nonneg h.gain h.strength
    (fun k => Matrix.of fun q c => F.three k q.1 c.1 c.2) (fun c => min (s c.1) (s c.2))
    (fun p => p.1.val < F.τ) (τ := F.τ)
    (fun _ hp => hp) (fun u => ((F.cut t ht).frozenThree fun x => start x u).submatrix Prod.fst id)
    (fun x u z c hc ha => by
      have h2 := hs x u c.1 (hc.trans_le (min_le_left _ _))
      have h2' := hs x u c.2 (hc.trans_le (min_le_right _ _))
      have h3 := h.sweep.before x u
      have h4 : min (min (start x u) (min (start c.1 u) (start c.2 u))) t = start x u := by
        have h5 : (step (x,u)).val < F.τ := ha
        omega
      simp only [Flow.frozenThree, Flow.cut, submatrix_apply, of_apply, id, h4]) (fun _ c => P c)
    fun k _ c => δ₂ k c.1 c.2
  have e1 := Insert.norm_rows (Equiv.prodPUnit (Fin K)) (keep (fun _ c => P c) (F.rowTwo s)) 4
  have e2 (u : Fin m) := Insert.norm_rows (Equiv.prodPUnit V)
    (keep (fun _ c => P c) ((F.cut t ht).frozenThree fun x => start x u)) 4
  have e3 := Insert.norm_rows (Equiv.prodPUnit (Fin K)) (keep (fun (k : Fin K) (c : V × V) =>
    P c ∧ k.val < min (s c.1) (s c.2) ∧ k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2)) 2
  have e4 : keep (fun (p : Fin K × Unit) (c : V × V) => P c ∧ p.1.val < min (s c.1) (s c.2) ∧
      p.1.val < F.τ) (Matrix.of fun p c => F.θ p.1 * (γ p.1 * F.three p.1.val (step.symm p.1).1
        c.1 c.2 + δ₂ p.1 c.1 c.2)) =
      (keep (fun _ c => P c) (F.rowTwo s)).submatrix (Equiv.prodPUnit (Fin K)) id := by
    refine Matrix.ext fun p c => ?_
    simp only [keep, of_apply, submatrix_apply, Flow.rowTwo, F.on_mul, Equiv.prodPUnit_apply, id,
      h.second]
    by_cases h2 : P c <;> by_cases h3 : p.1.val < min (s c.1) (s c.2) ∧ p.1.val < F.τ <;>
      simp only [h2, h3, true_and, false_and, and_self, ite_true, ite_false, one_mul, zero_mul]
  simp only [of_apply] at h1
  rw [e4, e1] at h1
  refine h1.trans (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) (le_of_eq ?_))
  · simp only [phaseMean, ← e2]
    rfl
  · simp only [moveThree, Fintype.sum_prod_type, univ_unique, sum_singleton]
  · rw [← e3]; rfl

/-- The rows of the second replies against both slots. -/
theorem rowTwo_le (h : Observed F step start γ δ₁ δ₂ l N)
    (hs : ∀ x u y, (step (x,u)).val < s y → start x u ≤ start y u) (P : V × V → Prop) :
    norm 4 (keep (fun _ c => P c) (F.rowTwo s)) ≤
      √2 * √(l * phaseMean fun u => keep (fun _ c => P c) (F.frozenThree fun x => start x u)) +
        √(l / m * (N^2 * moveThree F)) + 2 * norm 2 (keep (fun (k : Fin K) (c : V × V) => P c ∧
          k.val < min (s c.1) (s c.2) ∧ k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2)) :=
  rowTwo_before le_rfl (Nat.le_succ _) h hs P

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
