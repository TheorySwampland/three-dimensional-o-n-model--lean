module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Matching
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Sums over trails in a finite set of vertices and the determinant bound for a
single matching polynomial, dimer-hit/color-wick.md, lines 33–38 and 194–205. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset
open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι]

section Trail

variable {K M M' : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- The sum over trails from `i` to `j` through distinct vertices of `S`, weighted
by `φ` of the vertices which are left. -/
def trail (q : ι → ι → K) (j : ι) (φ : Finset ι → M) (S : Finset ι) (i : ι) : M :=
  q i j • φ S + ∑ x ∈ S.attach, q i x • trail q j φ (S.erase x) x
termination_by S.card
decreasing_by exact card_erase_lt_of_mem x.2

theorem trail_eq (q : ι → ι → K) (j : ι) (φ : Finset ι → M) (S : Finset ι) (i : ι) :
    trail q j φ S i = q i j • φ S + ∑ x ∈ S, q i x • trail q j φ (S.erase x) x := by
  rw [trail]
  congr 1
  exact sum_attach S fun x => q i x • trail q j φ (S.erase x) x

theorem trail_map (f : M →ₗ[K] M') (q : ι → ι → K) (j : ι) (φ : Finset ι → M) (S : Finset ι)
    (i : ι) : f (trail q j φ S i) = trail q j (fun T => f (φ T)) S i := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    rw [trail_eq, trail_eq, map_add, map_smul, map_sum]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [map_smul, ih _ (card_erase_lt_of_mem hx) _ _ rfl]

theorem trail_add (q : ι → ι → K) (j : ι) (φ ψ : Finset ι → M) (S : Finset ι) (i : ι) :
    trail q j (fun T => φ T + ψ T) S i = trail q j φ S i + trail q j ψ S i := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    rw [trail_eq, trail_eq q j φ, trail_eq q j ψ, smul_add,
      sum_congr rfl fun x hx => by rw [ih _ (card_erase_lt_of_mem hx) _ _ rfl, smul_add],
      sum_add_distrib]
    abel

theorem trail_smul (q : ι → ι → K) (j : ι) (c : K) (φ : Finset ι → M) (S : Finset ι) (i : ι) :
    trail q j (fun T => c • φ T) S i = c • trail q j φ S i :=
  (trail_map (LinearMap.lsmul K M c) q j φ S i).symm

end Trail

theorem trail_mono {q : ι → ι → ℝ} (hq : ∀ s t, 0 ≤ q s t) (j : ι) {φ ψ : Finset ι → ℝ}
    (h : ∀ T, φ T ≤ ψ T) (S : Finset ι) (i : ι) : trail q j φ S i ≤ trail q j ψ S i := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    rw [trail_eq, trail_eq q j ψ]
    refine add_le_add (mul_le_mul_of_nonneg_left (h S) (hq i j)) (sum_le_sum fun x hx => ?_)
    exact mul_le_mul_of_nonneg_left (ih _ (card_erase_lt_of_mem hx) _ _ rfl) (hq i x)

/-- A trail sum is at most the supremum of its weight times a constant. -/
theorem abs_trail_le {q : ι → ι → ℝ} (hq : ∀ s t, 0 ≤ q s t) (j : ι) {φ : Finset ι → ℝ} {B : ℝ}
    (h : ∀ T, |φ T| ≤ B) (S : Finset ι) (i : ι) :
    |trail q j φ S i| ≤ B * trail q j (fun _ => (1:ℝ)) S i := by
  have h1 (B : ℝ) : trail q j (fun _ => B) S i = B * trail q j (fun _ => (1:ℝ)) S i := by
    have := trail_smul q j B (fun _ => (1:ℝ)) S i
    simpa only [smul_eq_mul, mul_one] using this
  rw [abs_le, ← neg_mul, ← h1, ← h1]
  exact ⟨trail_mono hq j (fun T => (abs_le.mp (h T)).1) S i,
    trail_mono hq j (fun T => (abs_le.mp (h T)).2) S i⟩

section Bound

variable {b : ι → ℂ} {Q : ι → ι → ℂ} {q : ι → ι → ℝ}

/-- The determinant of a matching polynomial at two vertices is at most a trail sum. -/
theorem norm_determinant_le (hQ : ∀ s t, Q s t = Q t s) (hq : ∀ s t, ‖Q s t‖ ≤ q s t)
    {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    ‖matching b Q (insert i S) * matching b Q (insert j S) -
      matching b Q (insert i (insert j S)) * matching b Q S‖ ≤
        trail q j (fun T => ‖matching b Q T‖ ^ 2) S i := by
  induction hn : S.card using Nat.strong_induction_on generalizing S i with
  | _ n ih =>
    subst hn
    have hi' : i ∉ insert j S := by simp [hi, hij]
    let P := matching b Q
    let d (x : ι) : ℂ := P (insert x (S.erase x)) * P (insert j (S.erase x)) -
      P (insert x (insert j (S.erase x))) * P (S.erase x)
    have hd : ∀ x ∈ S, d x = P S * P (insert j (S.erase x)) - P (insert j S) * P (S.erase x) := by
      intro x hx
      simp only [d]
      rw [Finset.insert_comm, insert_erase hx]
    have hx : ∀ x ∈ S, (insert j S).erase x = insert j (S.erase x) := fun x hx =>
      erase_insert_of_ne (fun h => hj (h ▸ hx))
    have e : P (insert i S) * P (insert j S) - P (insert i (insert j S)) * P S =
        -(Q i j * P S ^ 2 + ∑ x ∈ S, Q i x * d x) := by
      have h1 : P (insert i S) = _ := matching_insert hQ hi
      have h2 : P (insert i (insert j S)) = _ := matching_insert hQ hi'
      have h5 : ∑ x ∈ S, Q i x * matching b Q ((insert j S).erase x) =
          ∑ x ∈ S, Q i x * P (insert j (S.erase x)) :=
        sum_congr rfl fun x h => by rw [hx x h]
      have h6 : ∑ x ∈ S, Q i x * d x = ∑ x ∈ S, Q i x * (P S * P (insert j (S.erase x))) -
          ∑ x ∈ S, Q i x * (P (insert j S) * P (S.erase x)) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun x h => by rw [hd x h, mul_sub]
      rw [h1, h2, sum_insert hj, erase_insert hj, h5, h6]
      have h3 : ∑ x ∈ S, Q i x * (P S * P (insert j (S.erase x))) =
          (∑ x ∈ S, Q i x * P (insert j (S.erase x))) * P S := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by ring
      have h4 : ∑ x ∈ S, Q i x * (P (insert j S) * P (S.erase x)) =
          (∑ x ∈ S, Q i x * P (S.erase x)) * P (insert j S) := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ => by ring
      rw [h3, h4]
      change (b i * P S + ∑ x ∈ S, Q i x * P (S.erase x)) * P (insert j S) -
        (b i * P (insert j S) + (Q i j * P S + ∑ x ∈ S, Q i x * P (insert j (S.erase x)))) * P S = _
      ring
    change ‖P (insert i S) * P (insert j S) - P (insert i (insert j S)) * P S‖ ≤ _
    rw [e, norm_neg, trail_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun x hx => ?_))
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hq i j) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul (hq i x) (ih _ (card_erase_lt_of_mem hx) (notMem_erase x S)
        (fun h => hj (mem_of_mem_erase h)) (fun h => hj (h ▸ hx)) rfl) (norm_nonneg _)
          ((norm_nonneg _).trans (hq i x))

/-- The estimate for one polynomial whose mean is off by a small residual. -/
theorem residual_bound {P U W : ℂ} {G a k : ℝ} (hk : 0 < k) (h : ‖U * U - W * P‖ ≤ G) :
    (conj U * U + conj P * W).re - 2 * a * (conj P * U).re - G ≤
      (2 / k ^ 2 + 1 / k) * ((conj P * U).re - a * (conj P * P).re) ^ 2 +
        k * (a ^ 2 + 2 * ‖W‖ + 2 * |a| * ‖U‖) := by
  have hP : (conj P * P).re = ‖P‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hU : (conj U * U).re = ‖U‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.add_re, hP, hU]
  set x := (conj P * U).re with hx
  have hG : 0 ≤ G := (norm_nonneg _).trans h
  rcases lt_or_ge ‖P‖ k with hs | hs
  · have h1 : ‖U‖ ^ 2 ≤ G + ‖W‖ * k := by
      calc ‖U‖ ^ 2 = ‖(U * U - W * P) + W * P‖ := by rw [sub_add_cancel, norm_mul, sq]
        _ ≤ ‖U * U - W * P‖ + ‖W * P‖ := norm_add_le _ _
        _ ≤ G + ‖W‖ * k := by
          rw [norm_mul]
          exact add_le_add h (mul_le_mul_of_nonneg_left hs.le (norm_nonneg _))
    have h2 : (conj P * W).re ≤ k * ‖W‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
    have h3 : |x| ≤ k * ‖U‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
    have h4 : -(a * x) ≤ |a| * (k * ‖U‖) :=
      (neg_le_abs _).trans ((abs_mul a x).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
    have h5 : 0 ≤ (2 / k ^ 2 + 1 / k) * (x - a * ‖P‖ ^ 2) ^ 2 := by positivity
    have h6 : 0 ≤ k * a ^ 2 := by positivity
    linarith
  · have hp : 0 < ‖P‖ ^ 2 := by have := hk.trans_le hs; positivity
    set p := ‖P‖ ^ 2 with hpd
    have hn : conj P * P = (p : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have h1 : (p : ℂ) * (conj P * W) = (conj P * U) ^ 2 - conj P ^ 2 * (U * U - W * P) := by
      rw [← hn]
      ring
    have h2 : p * (conj P * W).re = x ^ 2 - (conj P * U).im ^ 2 -
        (conj P ^ 2 * (U * U - W * P)).re := by
      have := congrArg Complex.re h1
      rw [Complex.re_ofReal_mul, Complex.sub_re, sq (conj P * U),
        Complex.mul_re (conj P * U) (conj P * U)] at this
      rw [this, ← hx]
      ring
    have h3 : -(p * G) ≤ (conj P ^ 2 * (U * U - W * P)).re := by
      have h4 : ‖conj P ^ 2 * (U * U - W * P)‖ ≤ p * G := by
        rw [norm_mul, norm_pow, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left h hp.le
      exact (neg_le_neg h4).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
    have h4 : p * ‖U‖ ^ 2 = x ^ 2 + (conj P * U).im ^ 2 := by
      have := Complex.normSq_apply (conj P * U)
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_pow] at this
      rw [this]
      ring
    have h5 : p * (‖U‖ ^ 2 + (conj P * W).re - G) ≤ 2 * x ^ 2 := by linarith
    have h6 : ‖U‖ ^ 2 + (conj P * W).re - G ≤ 2 * x ^ 2 / p := by
      rw [le_div_iff₀ hp]
      linarith
    let R := x - a * p
    have h7 : 2 * x ^ 2 / p - 2 * a * x = 2 * R ^ 2 / p + 2 * a * R := by
      simp only [R]
      field_simp
      ring
    have h8 : 2 * R ^ 2 / p ≤ 2 / k ^ 2 * R ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hk.le hs 2)
    have h9 : 2 * a * R ≤ 1 / k * R ^ 2 + k * a ^ 2 := by
      have : 0 ≤ (R - k * a) ^ 2 / k := by positivity
      have e : (R - k * a) ^ 2 / k = 1 / k * R ^ 2 + k * a ^ 2 - 2 * a * R := by
        field_simp
        ring
      linarith
    have h10 : 0 ≤ k * (2 * ‖W‖ + 2 * |a| * ‖U‖) := by positivity
    change _ ≤ (2 / k ^ 2 + 1 / k) * R ^ 2 + _
    linarith

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
