module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Contract
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Trail
import Mathlib.Tactic

/-! The bound for two copies of one tensor of matchings, dimer-hit/color-wick.md,
lines 136–205. The slots are read one after the other in unitary frames which
keep the prescribed real product, so only scalar matchings remain. The edge
weights enter through their Hilbert–Schmidt norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function FixedCenter.Large.Wick
open scoped ComplexConjugate

/-- The scalar estimate with a small deviation of the real product. -/
theorem phase_le {P U V W : ℂ} {G a k : ℝ} (hk : 0 < k) (h : ‖U * V - W * P‖ ≤ G) :
    (conj U * V + conj P * W).re - 2 * a * (conj P * V).re ≤ G +
      1 / k ^ 3 * ((conj P * U).re - a * (conj P * P).re) ^ 2 +
        k * (‖V‖ ^ 2 + 2 * ‖W‖ + 2 * |a| * ‖V‖) := by
  set R := (conj P * U).re - a * (conj P * P).re with hR
  have hG : 0 ≤ G := (norm_nonneg _).trans h
  rcases lt_or_ge ‖P‖ k with hs | hs
  · have h1 : (conj U * V).re ≤ G + k * ‖W‖ := by
      refine (Complex.re_le_norm _).trans ?_
      calc ‖conj U * V‖ = ‖(U * V - W * P) + W * P‖ := by
            rw [sub_add_cancel, norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ G + ‖W‖ * k := (norm_add_le _ _).trans (add_le_add h (by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)))
        _ = _ := by ring
    have h2 : (conj P * W).re ≤ k * ‖W‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
    have h3 : |(conj P * V).re| ≤ k * ‖V‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
    have h4 : -(a * (conj P * V).re) ≤ |a| * (k * ‖V‖) :=
      (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
    have h5 : 0 ≤ 1 / k ^ 3 * R ^ 2 := by positivity
    have h6 : 0 ≤ k * ‖V‖ ^ 2 := by positivity
    rw [Complex.add_re]
    linarith
  · have hp : 0 < ‖P‖ := hk.trans_le hs
    let Y : ℂ := conj U * V + conj P * W - 2 * a * (conj P * V)
    have hY : Y.re = (conj U * V + conj P * W).re - 2 * a * (conj P * V).re := by
      have : (2 * a * (conj P * V) : ℂ) = ((2 * a : ℝ) : ℂ) * (conj P * V) := by push_cast; ring
      rw [Complex.sub_re, this, Complex.re_ofReal_mul]
    have e1 : P * conj U + conj P * U - 2 * a * (P * conj P) = ((2 * R : ℝ) : ℂ) := by
      have h1 : P * conj U + conj P * U = ((2 * (conj P * U).re : ℝ) : ℂ) := by
        rw [← Complex.add_conj, map_mul, Complex.conj_conj, add_comm]
      have h2 : P * conj P = (((conj P * P).re : ℝ) : ℂ) := by
        rw [Complex.mul_conj, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [h1, h2, hR]
      push_cast
      ring
    have e2 : P * Y = V * ((2 * R : ℝ) : ℂ) - conj P * (U * V - W * P) := by
      rw [← e1]
      simp only [Y]
      ring
    have h1 : ‖P‖ * ‖Y‖ ≤ ‖P‖ * G + 2 * |R| * ‖V‖ := by
      rw [← norm_mul, e2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left h (norm_nonneg P)
      linarith
    have h2 : ‖Y‖ ≤ G + 2 * |R| * ‖V‖ / k := by
      have h3 : 2 * |R| * ‖V‖ ≤ ‖P‖ * (2 * |R| * ‖V‖ / k) := by
        rw [mul_div_assoc', le_div_iff₀ hk, mul_comm]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      refine le_of_mul_le_mul_left ?_ hp
      rw [mul_add]
      linarith
    have h3 : 2 * |R| * ‖V‖ / k ≤ 1 / k ^ 3 * R ^ 2 + k * ‖V‖ ^ 2 := by
      have h4 : 0 ≤ (|R| - k ^ 2 * ‖V‖) ^ 2 / k ^ 3 := by positivity
      have e : (|R| - k ^ 2 * ‖V‖) ^ 2 / k ^ 3 =
          1 / k ^ 3 * R ^ 2 + k * ‖V‖ ^ 2 - 2 * |R| * ‖V‖ / k := by
        rw [← sq_abs R]
        field_simp
        ring
      linarith
    have h4 : 0 ≤ k * (2 * ‖W‖ + 2 * |a| * ‖V‖) := by positivity
    have h5 := Complex.re_le_norm Y
    rw [hY] at h5
    linarith

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ} {S : Finset τ} {i j : τ}

/-- The second moments of two marked slots minus twice the product of the means. -/
def gain (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (S : Finset τ) (i j : τ) (a : ℝ)
    (η : τ → κ → ℂ) : ℝ :=
  (conj (polynomial β D (insert i S) η) * polynomial β D (insert j S) η +
    conj (polynomial β D S η) * polynomial β D (insert i (insert j S)) η).re -
      2 * a * (conj (polynomial β D S η) * polynomial β D (insert j S) η).re

/-- The deviation of the mean at the slot `i`. -/
def drift (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (S : Finset τ) (i : τ) (a : ℝ)
    (η : τ → κ → ℂ) : ℝ :=
  (conj (polynomial β D S η) * polynomial β D (insert i S) η).re -
    a * (conj (polynomial β D S η) * polynomial β D S η).re

/-- The root mean square of an edge weight over the slots in `R`. -/
def spread (D : τ → τ → κ → κ → ℂ) (R : Finset τ) (η : τ → κ → ℂ) (b c : τ) : ℝ :=
  √(trace R (fun η => ‖lift η D b c‖ ^ 2) η)

/-- The square of a polynomial averaged over the slots in `R`. -/
def weight (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (R : Finset τ) (η : τ → κ → ℂ)
    (T : Finset τ) : ℝ := trace R (fun η => ‖polynomial β D T η‖ ^ 2) η

section Form

variable (hD : ∀ a b k l, D a b k l = D b a l k)
include hD

omit [Fintype τ] [DecidableEq κ] in
theorem product_form {T T' : Finset τ} {a : τ} (ha : a ∈ T) (ha' : a ∈ T') (η : τ → κ → ℂ) :
    IsForm fun x => (conj (polynomial β D T (update η a x)) *
      polynomial β D T' (update η a x)).re := by
  obtain ⟨m, hm⟩ := polynomial_linear (β := β) hD ha η
  obtain ⟨m', hm'⟩ := polynomial_linear (β := β) hD ha' η
  simp only [hm, hm']
  exact IsForm.mul m m'

omit [Fintype τ] [DecidableEq κ] in
theorem gain_form {a : τ} (ha : a ∈ S) (c : ℝ) (η : τ → κ → ℂ) :
    IsForm fun x => gain β D S i j c (update η a x) := by
  have h1 := product_form (β := β) hD (mem_insert_of_mem (b := i) ha) (mem_insert_of_mem (b := j) ha) η
  have h2 := product_form (β := β) hD ha (mem_insert_of_mem (b := i) (mem_insert_of_mem (b := j) ha)) η
  have h3 := (product_form (β := β) hD ha (mem_insert_of_mem (b := j) ha) η).const_mul (-(2 * c))
  refine ((h1.add h2).add h3).imp fun M hM x => Eq.trans ?_ (hM x)
  simp only [gain, Complex.add_re]
  ring

omit [Fintype τ] [DecidableEq κ] in
theorem drift_form {a : τ} (ha : a ∈ S) (c : ℝ) (η : τ → κ → ℂ) :
    IsForm fun x => drift β D S i c (update η a x) := by
  have h1 := product_form (β := β) hD ha (mem_insert_of_mem (b := i) ha) η
  have h2 := (product_form (β := β) hD ha ha η).const_mul (-c)
  refine (h1.add h2).imp fun M hM x => Eq.trans ?_ (hM x)
  simp only [drift]
  ring

omit [Fintype τ] [DecidableEq κ] in
theorem square_form {T : Finset τ} {a : τ} (ha : a ∈ T) (η : τ → κ → ℂ) :
    IsForm fun x => ‖polynomial β D T (update η a x)‖ ^ 2 := by
  obtain ⟨m, hm⟩ := polynomial_linear (β := β) hD ha η
  simp only [hm]
  exact IsForm.normSq m

/-- The bound with the slots in `R` averaged. The other slots carry any bounded vectors. -/
theorem trace_gain_le (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (c : ℝ) {k B : ℝ} (hk : 0 < k)
    (hB : ∀ η : τ → κ → ℂ, (∀ a l, ‖η a l‖ ≤ Fintype.card κ) → ∀ T, ‖polynomial β D T η‖ ≤ B)
    (R : Finset τ) (hR : R ⊆ S) (η : τ → κ → ℂ) (hη : ∀ a l, ‖η a l‖ ≤ Fintype.card κ) :
    trace R (gain β D S i j c) η ≤ trail (spread D R η) j (weight β D R η) S i +
      1 / k ^ 3 * trace R (drift β D S i c) η ^ 2 + k * (B ^ 2 + 2 * B + 2 * |c| * B) := by
  induction R using Finset.induction_on generalizing η with
  | empty =>
    have hd := norm_determinant_le (lift_comm hD η) (b := pull η β) (q := spread D ∅ η)
      (fun s t => by rw [spread, trace_empty, Real.sqrt_sq (norm_nonneg _)]) hi hj hij
    have h := phase_le (a := c) hk hd
    simp only [trace_empty]
    have hw : weight β D ∅ η = fun T => ‖matching (pull η β) (lift η D) T‖ ^ 2 := by
      funext T
      rw [weight, trace_empty]
      rfl
    rw [hw]
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hk.le))
    have h1 := hB η hη (insert j S)
    have h2 := hB η hη (insert i (insert j S))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * |c|)
    change ‖polynomial β D (insert j S) η‖ ^ 2 + 2 * ‖polynomial β D (insert i (insert j S)) η‖ +
      2 * |c| * ‖polynomial β D (insert j S) η‖ ≤ _
    linarith
  | insert a R ha ih =>
    have haS : a ∈ S := hR (mem_insert_self a R)
    have hia : i ≠ a := fun h => hi (h ▸ haS)
    have hja : j ≠ a := fun h => hj (h ▸ haS)
    obtain ⟨U, hU, hUc⟩ := exists_frame (trace_form ha (drift_form (β := β) (i := i) hD haS c) η)
    let ζ (s : κ → ℤˣ) := update η a (frame U s)
    have hζ (s : κ → ℤˣ) : ∀ b l, ‖ζ s b l‖ ≤ Fintype.card κ := by
      intro b l
      by_cases hb : b = a
      · subst hb
        simpa [ζ] using norm_frame_le hU s l
      · simpa [ζ, hb] using hη b l
    have hform {g : (τ → κ → ℂ) → ℝ} (hg : ∀ η, IsForm fun x => g (update η a x)) :
        trace (insert a R) g η = avg fun s => trace R g (ζ s) := by
      rw [trace_insert ha]
      exact (avg_frame_eq hU (trace_form ha hg η)).symm
    have hfree {g : (τ → κ → ℂ) → ℝ} (hg : ∀ η x, g (update η a x) = g η) (s : κ → ℤˣ) :
        trace R g (ζ s) = trace (insert a R) g η := by
      rw [trace_insert_free ha hg]
      exact trace_free ha hg η _
    have hdrift (s : κ → ℤˣ) : trace R (drift β D S i c) (ζ s) =
        trace (insert a R) (drift β D S i c) η := by
      rw [trace_insert ha]
      exact hUc s
    rw [hform (gain_form hD haS c)]
    have h1 := avg_mono fun s => ih ((subset_insert a R).trans hR) (ζ s) (hζ s)
    refine h1.trans ?_
    simp only [hdrift]
    rw [avg_add, avg_add, avg_const, avg_const]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have hsq (R : Finset τ) (η : τ → κ → ℂ) (b b' : τ) :
        spread D R η b b' ^ 2 = trace R (fun η => ‖lift η D b b'‖ ^ 2) η :=
      Real.sq_sqrt (trace_nonneg fun _ => sq_nonneg _)
    have hlift {b : τ} (hb : b ≠ a) (η : τ → κ → ℂ) :
        IsForm fun x => ‖lift (update η a x) D a b‖ ^ 2 := by
      simp only [lift_update hb]
      exact IsForm.normSq _
    have hq {b : τ} (hb : b ≠ a) : avg (fun s => spread D R (ζ s) a b ^ 2) =
        spread D (insert a R) η a b ^ 2 := by
      simp only [hsq]
      exact (hform fun η => hlift hb η).symm
    have hswap (R : Finset τ) (η : τ → κ → ℂ) (b : τ) : spread D R η b a = spread D R η a b := by
      simp only [spread, lift_comm hD _ b a]
    refine avg_trail_le (a := a) (q' := spread D (insert a R) η) (φ' := weight β D (insert a R) η) (fun b b' => Real.sqrt_nonneg _)
      (fun T => trace_nonneg fun _ => sq_nonneg _) (fun s b b' hb hb' => ?_) (fun b hb => ?_)
      (fun b hb => ?_) (fun T => ?_) (fun s T hT => ?_) hja hj hia hi hij
    · exact congrArg Real.sqrt (hfree (g := fun η => ‖lift η D b b'‖ ^ 2)
        (fun η x => by rw [lift_update_of_ne hb hb']) s)
    · simp only [hswap]
      exact (hq hb).le
    · exact (hq hb).le
    · by_cases hT : a ∈ T
      · exact (hform fun η => square_form hD hT η).ge
      · have h2 (s : κ → ℤˣ) : weight β D R (ζ s) T = weight β D (insert a R) η T :=
          hfree (g := fun η => ‖polynomial β D T η‖ ^ 2)
            (fun η x => by rw [polynomial_update_of_notMem hT]) s
        simp only [h2, avg_const, le_refl]
    · exact hfree (g := fun η => ‖polynomial β D T η‖ ^ 2)
        (fun η x => by rw [polynomial_update_of_notMem hT]) s

end Form

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
