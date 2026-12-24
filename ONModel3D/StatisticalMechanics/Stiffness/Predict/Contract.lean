module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Frame
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Matching
import Mathlib.Tactic

/-! Matching polynomials of vector weights read in one vector at every slot,
dimer-hit/color-wick.md, lines 179–194. Such a reading is linear in the vector
at each slot which occurs, and the average over sign vectors at a set of slots
can be taken one slot at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function FixedCenter.Large.Wick
open scoped ComplexConjugate

variable {τ κ : Type*}

section Weight

variable [Fintype κ]

/-- The vertex weight read in the vectors `η`. -/
def pull (η : τ → κ → ℂ) (β : τ → κ → ℂ) (a : τ) : ℂ := ∑ k, η a k * β a k

/-- The edge weight read in the vectors `η`. -/
def lift (η : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (a b : τ) : ℂ :=
  ∑ k, ∑ l, η a k * η b l * D a b k l

theorem lift_comm {D : τ → τ → κ → κ → ℂ} (hD : ∀ a b k l, D a b k l = D b a l k)
    (η : τ → κ → ℂ) (a b : τ) : lift η D a b = lift η D b a := by
  rw [lift, lift, sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [hD a b]; ring

variable [DecidableEq τ] {η : τ → κ → ℂ} {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ}

theorem pull_update (a : τ) (x : κ → ℂ) : pull (update η a x) β a = ∑ k, x k * β a k := by
  simp [pull]

theorem pull_update_of_ne {a b : τ} (h : b ≠ a) (x : κ → ℂ) :
    pull (update η a x) β b = pull η β b := by simp [pull, h]

theorem lift_update {a b : τ} (h : b ≠ a) (x : κ → ℂ) :
    lift (update η a x) D a b = ∑ k, x k * ∑ l, η b l * D a b k l := by
  simp only [lift, update_self, update_of_ne h, mul_sum, mul_assoc]

theorem lift_update_of_ne {a b c : τ} (hb : b ≠ a) (hc : c ≠ a) (x : κ → ℂ) :
    lift (update η a x) D b c = lift η D b c := by simp [lift, hb, hc]

end Weight

section Matching

variable [DecidableEq τ] {K : Type*} [CommRing K]

/-- A matching polynomial only reads the weights inside its set. -/
theorem matching_congr {b b' : τ → K} {Q Q' : τ → τ → K} {S : Finset τ}
    (hb : ∀ a ∈ S, b a = b' a) (hQ : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Q a c = Q' a c) :
    matching b Q S = matching b' Q' S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp only [matching_empty]
    have hs := h.choose_spec
    have hc := card_erase_lt_of_mem hs
    have h1 (T : Finset τ) (hT : T ⊆ S) (hTc : T.card < S.card) : matching b Q T = matching b' Q' T :=
      ih _ hTc (fun a ha => hb a (hT ha)) (fun a ha c hc => hQ a (hT ha) c (hT hc)) rfl
    rw [matching_choose h, matching_choose h, resolve, resolve, hb _ hs,
      h1 _ (erase_subset _ _) hc]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [hQ _ hs t (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm,
      h1 _ ((erase_subset _ _).trans (erase_subset _ _)) (card_erase_le.trans_lt hc)]

end Matching

section Reading

variable [Fintype κ] [DecidableEq τ] {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ}

/-- The matching polynomial read in the vectors `η`. -/
def polynomial (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (T : Finset τ) (η : τ → κ → ℂ) : ℂ :=
  matching (pull η β) (lift η D) T

theorem polynomial_update_of_notMem {T : Finset τ} {a : τ} (ha : a ∉ T) (η : τ → κ → ℂ)
    (x : κ → ℂ) : polynomial β D T (update η a x) = polynomial β D T η :=
  matching_congr (fun _ hb => pull_update_of_ne (ne_of_mem_of_not_mem hb ha) x)
    fun _ hb _ hc _ => lift_update_of_ne (ne_of_mem_of_not_mem hb ha) (ne_of_mem_of_not_mem hc ha) x

/-- The reading is linear in the vector at a slot of its set. -/
theorem polynomial_linear (hD : ∀ a b k l, D a b k l = D b a l k) {T : Finset τ} {a : τ}
    (ha : a ∈ T) (η : τ → κ → ℂ) : ∃ m : κ → ℂ, ∀ x, polynomial β D T (update η a x) =
      ∑ k, x k * m k := by
  refine ⟨fun k => β a k * polynomial β D (T.erase a) η + ∑ t ∈ T.erase a,
    (∑ l, η t l * D a t k l) * polynomial β D ((T.erase a).erase t) η, fun x => ?_⟩
  have h0 : a ∉ T.erase a := notMem_erase a T
  rw [polynomial, matching_eq (lift_comm hD _) ha, pull_update]
  change _ * polynomial β D (T.erase a) (update η a x) + ∑ t ∈ T.erase a, _ *
    polynomial β D ((T.erase a).erase t) (update η a x) = _
  rw [polynomial_update_of_notMem h0]
  have h1 : ∀ t ∈ T.erase a, lift (update η a x) D a t *
      polynomial β D ((T.erase a).erase t) (update η a x) = ∑ k, x k *
        ((∑ l, η t l * D a t k l) * polynomial β D ((T.erase a).erase t) η) := by
    intro t ht
    rw [polynomial_update_of_notMem (fun h => h0 (mem_of_mem_erase h)),
      lift_update (ne_of_mem_erase ht), sum_mul]
    exact sum_congr rfl fun k _ => by rw [mul_assoc]
  rw [sum_congr rfl h1, sum_comm, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, mul_sum]
  ring

end Reading

section Fill

variable [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

/-- Sign vectors at the slots in `R`. -/
def fill (R : Finset τ) (σ : τ → κ → ℤˣ) (η : τ → κ → ℂ) : τ → κ → ℂ :=
  fun a => if a ∈ R then fun k => (sign (σ a) k : ℂ) else η a

/-- The average over sign vectors at the slots in `R`. -/
def trace (R : Finset τ) (g : (τ → κ → ℂ) → ℝ) (η : τ → κ → ℂ) : ℝ :=
  avg fun σ : τ → κ → ℤˣ => g (fill R σ η)

variable {R : Finset τ} {a : τ} {g : (τ → κ → ℂ) → ℝ} {η : τ → κ → ℂ}

theorem trace_empty : trace ∅ g η = g η := by
  have h (σ : τ → κ → ℤˣ) : fill ∅ σ η = η := by
    funext a
    simp [fill]
  simp only [trace, h, avg_const]

/-- One coordinate can be drawn again. -/
theorem avg_update {X : Type*} [Fintype X] [Nonempty X] (a : τ) (g : (τ → X) → ℝ) :
    avg (fun s => avg fun σ => g (update σ a s)) = avg g := by
  let Φ (p : X × (τ → X)) : X × (τ → X) := (p.2 a, update p.2 a p.1)
  have hΦ : Involutive Φ := fun p => by simp [Φ]
  have h := Equiv.sum_comp hΦ.toPerm fun p => g p.2
  simp only [Involutive.coe_toPerm, Φ, Fintype.sum_prod_type, sum_const, nsmul_eq_mul, card_univ] at h
  simp only [avg, ← sum_div, h]
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

omit [Fintype τ] [Fintype κ] [DecidableEq κ] in
theorem fill_update (ha : a ∉ R) (σ : τ → κ → ℤˣ) (x : κ → ℂ) :
    fill R σ (update η a x) = update (fill R σ η) a x := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [fill, ha]
  · simp [fill, hb]

theorem trace_insert (ha : a ∉ R) : trace (insert a R) g η =
    avg fun s : κ → ℤˣ => trace R g (update η a fun k => sign s k) := by
  rw [trace, ← avg_update a]
  refine congrArg avg (funext fun s => congrArg avg (funext fun σ => congrArg g ?_))
  rw [fill_update ha]
  funext b
  by_cases hb : b = a
  · subst hb
    simp [fill]
  · simp [fill, hb]

theorem trace_form (ha : a ∉ R) (h : ∀ η, IsForm fun x => g (update η a x)) (η : τ → κ → ℂ) :
    IsForm fun x => trace R g (update η a x) := by
  simp only [trace, fill_update ha]
  exact IsForm.avg fun σ => h _

theorem trace_free (ha : a ∉ R) (h : ∀ η x, g (update η a x) = g η) (η : τ → κ → ℂ) (x : κ → ℂ) :
    trace R g (update η a x) = trace R g η := by
  simp only [trace, fill_update ha, h]

theorem trace_insert_free (ha : a ∉ R) (h : ∀ η x, g (update η a x) = g η) :
    trace (insert a R) g η = trace R g η := by
  rw [trace_insert ha]
  simp only [trace_free ha h, avg_const]

theorem trace_nonneg (h : ∀ η, 0 ≤ g η) : 0 ≤ trace R g η := avg_nonneg fun _ => h _

end Fill

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
