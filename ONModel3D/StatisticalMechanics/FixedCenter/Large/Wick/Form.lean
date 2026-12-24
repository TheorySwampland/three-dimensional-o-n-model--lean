module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Trail
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Shift
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! Forms of a polynomial and a conjugate polynomial with a cross weight,
dimer-hit/color-wick.md, lines 214–262. Without a cross weight they factor. A
nonnegative rank-one part of the cross weight is removed by a complex shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset
open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι]

/-- A vertex weight and its conjugate. -/
def mirror (β : ι → ℂ) : ι ⊕ ι → ℂ := Sum.elim (fun s => conj (β s)) β

/-- The edge weight `Q`, its conjugate and the cross weight `R`. -/
def bridge (Q : ι → ι → ℂ) (R : ι → ι → ℝ) : ι ⊕ ι → ι ⊕ ι → ℂ
  | .inl s, .inl t => conj (Q s t)
  | .inl s, .inr t => R s t
  | .inr s, .inl t => R s t
  | .inr s, .inr t => Q s t

/-- All forms of the pair of weights. -/
def form (β : ι → ℂ) (Q : ι → ι → ℂ) (R : ι → ι → ℝ) : Finset (ι ⊕ ι) → ℂ :=
  matching (mirror β) (bridge Q R)

variable {β : ι → ℂ} {Q : ι → ι → ℂ} {R : ι → ι → ℝ}

omit [DecidableEq ι] in
theorem bridge_comm (hQ : ∀ s t, Q s t = Q t s) (hR : ∀ s t, R s t = R t s) (s t : ι ⊕ ι) :
    bridge Q R s t = bridge Q R t s := by
  rcases s with s | s <;> rcases t with t | t <;> simp only [bridge] <;>
    first | rw [hQ] | rw [hR]

private theorem erase_inl (S T : Finset ι) (s : ι) :
    (S.disjSum T).erase (.inl s) = (S.erase s).disjSum T := by
  ext x
  rcases x with x | x <;> simp

private theorem erase_inr (S T : Finset ι) (s : ι) :
    (S.disjSum T).erase (.inr s) = S.disjSum (T.erase s) := by
  ext x
  rcases x with x | x <;> simp

/-- Without cross weight a form is a product. -/
theorem form_zero (hQ : ∀ s t, Q s t = Q t s) (S T : Finset ι) :
    form β Q (fun _ _ => 0) (S.disjSum T) = conj (matching β Q S) * matching β Q T := by
  have hB := bridge_comm (R := fun _ _ => 0) hQ (fun _ _ => rfl)
  induction hn : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · have : (∅ : Finset ι).disjSum (∅ : Finset ι) = ∅ := by simp
        rw [this, form, matching_empty, matching_empty, map_one, one_mul]
      · have hc := card_erase_lt_of_mem hs
        have h0 := matching_eq (b := mirror β) hB
          (S := (∅ : Finset ι).disjSum T) (s := .inr s) (by simpa using hs)
        rw [form, h0, erase_inr, sum_disjSum, sum_empty, zero_add, matching_eq hQ hs]
        change β s * form β Q (fun _ _ => 0) _ + ∑ x ∈ T.erase s, Q s x * form β Q (fun _ _ => 0) _ = _
        rw [ih _ (by simpa using hc) _ _ rfl, matching_empty, map_one, one_mul, one_mul]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        rw [erase_inr, ih _ (by simpa using (card_erase_le).trans_lt hc) _ _ rfl, matching_empty,
          map_one, one_mul]
    · have hc := card_erase_lt_of_mem hs
      have h0 := matching_eq (b := mirror β) hB
        (S := S.disjSum T) (s := .inl s) (by simpa using hs)
      rw [form, h0, erase_inl, sum_disjSum, matching_eq hQ hs]
      have hz : ∑ x ∈ T, bridge Q (fun _ _ => 0) (.inl s) (.inr x) * matching (mirror β)
          (bridge Q fun _ _ => 0) (((S.erase s).disjSum T).erase (.inr x)) = 0 :=
        sum_eq_zero fun x _ => by simp [bridge]
      rw [hz, add_zero, map_add, map_mul, map_sum, add_mul, sum_mul]
      change conj (β s) * form β Q (fun _ _ => 0) _ +
        ∑ x ∈ S.erase s, conj (Q s x) * form β Q (fun _ _ => 0) _ = _
      rw [ih _ (by omega) _ _ rfl]
      congr 1
      · ring
      · refine sum_congr rfl fun t _ => ?_
        rw [erase_inl, ih _ (Nat.add_lt_add_right ((card_erase_le).trans_lt hc) _) _ _ rfl,
          map_mul, mul_assoc]

/-- The direction of a step in the phase `e`. -/
def step (e : ℂ) (y : ι → ℝ) : ι ⊕ ι → ℂ := mirror fun s => e * y s

omit [DecidableEq ι] in
theorem mirror_step (g : ℝ) (e : ℂ) (y : ι → ℝ) :
    mirror (fun s => β s + g * (e * y s)) = fun s => mirror β s + g * step e y s := by
  funext s
  rcases s with s | s <;> simp [mirror, step]

omit [DecidableEq ι] in
theorem bridge_step {e : ℂ} (he : ‖e‖ = 1) (y : ι → ℝ) :
    bridge (fun s t => Q s t - e ^ 2 * (y s * y t)) R =
      fun s t => bridge Q (fun s t => R s t + y s * y t) s t - step e y s * step e y t := by
  have h : conj e * e = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he]
    norm_num
  funext s t
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [bridge, step, mirror, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_pow,
      Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul]
  · ring
  · linear_combination (y s * y t : ℂ) * h
  · linear_combination (y s * y t : ℂ) * h
  · ring

/-- The expansion of a form in one step. -/
theorem form_step (hQ : ∀ s t, Q s t = Q t s) (hR : ∀ s t, R s t = R t s) {e : ℂ} (he : ‖e‖ = 1)
    (g : ℝ) (y : ι → ℝ) (S : Finset (ι ⊕ ι)) :
    form (fun s => β s + g * (e * y s)) (fun s t => Q s t - e ^ 2 * (y s * y t)) R S =
      ∑ A ∈ S.powerset, hermite (g : ℂ) A.card * (∏ s ∈ A, step e y s) *
        form β Q (fun s t => R s t + y s * y t) (S \ A) := by
  rw [form, mirror_step, bridge_step he]
  exact matching_shift (bridge_comm hQ fun s t => by rw [hR, mul_comm (y s)]) _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
