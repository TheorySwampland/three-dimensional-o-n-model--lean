module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Matching
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Matching polynomials under a simultaneous shift of the vertex weights and a
rank-one change of the edge weights, dimer-hit/color-wick.md, lines 214–262. The
coefficients are the Hermite polynomials, so for a sign `g` the change is linear
up to third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset

variable {ι : Type*} [DecidableEq ι] {K : Type*} [CommRing K]

/-- Hermite polynomials. -/
def hermite (g : K) : ℕ → K
  | 0 => 1
  | 1 => g
  | n + 2 => g * hermite g (n + 1) - (n + 1) * hermite g n

theorem hermite_succ (g : K) (n : ℕ) :
    hermite g (n + 1) = g * hermite g n - n * hermite g (n - 1) := by
  cases n with
  | zero => simp [hermite]
  | succ n => rw [hermite]; push_cast; rfl

theorem hermite_neg (g : K) (n : ℕ) : hermite (-g) n = (-1) ^ n * hermite g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [hermite]
    | 1 => simp [hermite]
    | n + 2 =>
      rw [hermite, hermite, ih (n+1) (by omega), ih n (by omega)]
      ring

private theorem sum_marked (T : Finset ι) (f : ℕ → K) (x : ι → K) (P : Finset ι → K) :
    ∑ A ∈ T.powerset, (A.card : K) * f (A.card - 1) * (∏ s ∈ A, x s) * P (T \ A) =
      ∑ t ∈ T, x t * ∑ B ∈ (T.erase t).powerset,
        f B.card * (∏ s ∈ B, x s) * P (T.erase t \ B) := by
  have h1 : ∀ A ∈ T.powerset, (A.card : K) * f (A.card - 1) * (∏ s ∈ A, x s) * P (T \ A) =
      ∑ t ∈ A, f (A.card - 1) * (∏ s ∈ A, x s) * P (T \ A) := fun A _ => by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl h1, sum_comm' (t' := T) (s' := fun t => T.powerset.filter (t ∈ ·))
    (by
      intro A t
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h, h.1 h.2⟩, fun h => h.1⟩)]
  refine sum_congr rfl fun t ht => ?_
  rw [mul_sum]
  refine sum_nbij' (fun A => A.erase t) (fun B => insert t B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA ⊢
    exact erase_subset_erase t hA.1
  · intro B hB
    simp only [mem_filter, mem_powerset] at hB ⊢
    exact ⟨insert_subset ht (hB.trans (erase_subset _ _)), mem_insert_self _ _⟩
  · intro A hA
    exact insert_erase (mem_filter.mp hA).2
  · intro B hB
    exact erase_insert fun h => notMem_erase t T (mem_powerset.mp hB h)
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    have e : T.erase t \ A.erase t = T \ A := by
      ext s
      simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun h => h2 (h ▸ hA.2), h1⟩, fun h => h2 h.2⟩
    rw [e, card_erase_of_mem hA.2, ← mul_prod_erase A x hA.2]
    ring

variable {b : ι → K} {Q : ι → ι → K}

/-- The change of a matching polynomial under a rank-one step. -/
theorem matching_shift (hQ : ∀ s t, Q s t = Q t s) (g : K) (x : ι → K) (S : Finset ι) :
    matching (fun s => b s + g * x s) (fun s t => Q s t - x s * x t) S =
      ∑ A ∈ S.powerset, hermite g A.card * (∏ s ∈ A, x s) * matching b Q (S \ A) := by
  have hQ' : ∀ s t, Q s t - x s * x t = Q t s - x t * x s := fun s t => by rw [hQ s t]; ring
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp [matching_empty, hermite]
    obtain ⟨T, hsT, rfl⟩ : ∃ T, s ∉ T ∧ insert s T = S :=
      ⟨S.erase s, notMem_erase s S, insert_erase hs⟩
    have hc : T.card < (insert s T).card := by rw [card_insert_of_notMem hsT]; omega
    have hc' (t : ι) : (T.erase t).card < (insert s T).card := (card_erase_le).trans_lt hc
    rw [matching_insert hQ' hsT, ih _ hc T rfl, sum_powerset_insert hsT]
    have h1 : ∀ A ∈ T.powerset, hermite g A.card * (∏ s ∈ A, x s) *
        matching b Q (insert s T \ A) =
          b s * (hermite g A.card * (∏ s ∈ A, x s) * matching b Q (T \ A)) +
            ∑ t ∈ T \ A, Q s t * (hermite g A.card * (∏ s ∈ A, x s) *
              matching b Q (T.erase t \ A)) := by
      intro A hA
      have hsA : s ∉ A := fun h => hsT (mem_powerset.mp hA h)
      rw [insert_sdiff_of_notMem _ hsA, matching_insert hQ (fun h => hsT (mem_sdiff.mp h).1),
        mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun t _ => ?_
        rw [erase_sdiff_comm]
        ring
    have h2 : ∀ A ∈ T.powerset, hermite g (insert s A).card * (∏ s ∈ insert s A, x s) *
        matching b Q (insert s T \ insert s A) =
          g * x s * (hermite g A.card * (∏ s ∈ A, x s) * matching b Q (T \ A)) -
            x s * ((A.card : K) * hermite g (A.card - 1) * (∏ s ∈ A, x s) *
              matching b Q (T \ A)) := by
      intro A hA
      have hsA : s ∉ A := fun h => hsT (mem_powerset.mp hA h)
      have e : insert s T \ insert s A = T \ A := by
        ext t
        simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨h | h, h1, h2⟩
          · exact absurd h h1
          · exact ⟨h, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => hsT (h ▸ h1), h2⟩
      rw [card_insert_of_notMem hsA, prod_insert hsA, e, hermite_succ]
      ring
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, sum_marked T (hermite g) x (matching b Q)]
    have h3 : ∑ A ∈ T.powerset, ∑ t ∈ T \ A, Q s t * (hermite g A.card * (∏ s ∈ A, x s) *
        matching b Q (T.erase t \ A)) = ∑ t ∈ T, Q s t * ∑ A ∈ (T.erase t).powerset,
          hermite g A.card * (∏ s ∈ A, x s) * matching b Q (T.erase t \ A) := by
      rw [sum_comm' (t' := T) (s' := fun t => (T.erase t).powerset)]
      · exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
      · intro A t
        simp only [mem_powerset, mem_sdiff, subset_erase]
        tauto
    have h4 : ∑ t ∈ T, (Q s t - x s * x t) * matching (fun s => b s + g * x s)
        (fun s t => Q s t - x s * x t) (T.erase t) =
          ∑ t ∈ T, Q s t * (∑ A ∈ (T.erase t).powerset,
            hermite g A.card * (∏ s ∈ A, x s) * matching b Q (T.erase t \ A)) -
          x s * ∑ t ∈ T, x t * ∑ A ∈ (T.erase t).powerset,
            hermite g A.card * (∏ s ∈ A, x s) * matching b Q (T.erase t \ A) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [ih _ (hc' t) _ rfl]
      ring
    rw [h3, h4]
    ring

/-- Matching polynomials are bounded by a power of the total weight. -/
theorem norm_matching_le {b : ι → ℂ} {Q : ι → ι → ℂ} {B M D : ℝ} {N : ℕ} (hM : 0 ≤ M)
    (hb : ∀ s, ‖b s‖ ≤ B) (hQ : ∀ s t, ‖Q s t‖ ≤ M) (hD : B + N * M ≤ D) (hD1 : 1 ≤ D)
    (S : Finset ι) (hS : S.card ≤ N) : ‖matching b Q S‖ ≤ D ^ S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp [matching_empty]
    have hs := h.choose_spec
    set s := h.choose with hsd
    have hD0 : 0 ≤ D := zero_le_one.trans hD1
    have hc : (S.erase s).card + 1 = S.card := card_erase_add_one hs
    have h1 : ‖matching b Q (S.erase s)‖ ≤ D ^ (S.erase s).card := ih _ (by omega) _ (by omega) rfl
    have h2 : ∀ t ∈ S.erase s, ‖Q s t * matching b Q ((S.erase s).erase t)‖ ≤
        M * D ^ (S.erase s).card := by
      intro t ht
      have hc2 : ((S.erase s).erase t).card + 1 = (S.erase s).card := card_erase_add_one ht
      rw [norm_mul]
      refine mul_le_mul (hQ s t) ((ih _ (by omega) _ (by omega) rfl).trans ?_) (norm_nonneg _) hM
      exact pow_le_pow_right₀ hD1 (by omega)
    have e : matching b Q S = b s * matching b Q (S.erase s) +
        ∑ t ∈ S.erase s, Q s t * matching b Q ((S.erase s).erase t) := matching_choose h
    have h3 : ‖∑ t ∈ S.erase s, Q s t * matching b Q ((S.erase s).erase t)‖ ≤
        N * M * D ^ (S.erase s).card := by
      refine (norm_sum_le_of_le _ h2).trans ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact_mod_cast (by omega : (S.erase s).card ≤ N)
    have hB : 0 ≤ D ^ (S.erase s).card := by positivity
    calc ‖matching b Q S‖ ≤ B * D ^ (S.erase s).card + N * M * D ^ (S.erase s).card := by
          rw [e]
          refine (norm_add_le _ _).trans (add_le_add ?_ h3)
          rw [norm_mul]
          exact mul_le_mul (hb s) h1 (norm_nonneg _) ((norm_nonneg _).trans (hb s))
      _ = (B + N * M) * D ^ (S.erase s).card := by ring
      _ ≤ D * D ^ (S.erase s).card := mul_le_mul_of_nonneg_right hD hB
      _ = D ^ S.card := by rw [← hc, pow_succ, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
