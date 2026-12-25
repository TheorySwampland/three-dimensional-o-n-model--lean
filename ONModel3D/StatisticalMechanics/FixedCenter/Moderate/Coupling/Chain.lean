module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Site
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Algebra.BigOperators.Fin

/-! The ordered comparison of two weights on a finite product of chains. The sites are
revealed one after the other. The lattice inequality gives the order of the
likelihood ratios of the marginals, and the entropies add up along the sites,
critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open Finset

variable {M : ℕ}

/-- The number of the sites at which the second point is larger by a factor `K`. -/
def count {I : Type*} [Fintype I] (K : ℝ) (x y : I → Fin M) : ℝ :=
  ∑ i, if K * ((x i).val + 1) < ((y i).val + 1 : ℝ) then 1 else 0

theorem count_cons {n : ℕ} (K : ℝ) (i j : Fin M) (x y : Fin n → Fin M) :
    count K (Fin.cons i x : Fin (n+1) → Fin M) (Fin.cons j y) =
      (if K * (i.val + 1) < (j.val + 1 : ℝ) then 1 else 0) + count K x y := by
  simp only [count, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem cons_inf {n : ℕ} (i j : Fin M) (x y : Fin n → Fin M) :
    (Fin.cons i x : Fin (n+1) → Fin M) ⊓ Fin.cons j y = Fin.cons (i ⊓ j) (x ⊓ y) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem cons_sup {n : ℕ} (i j : Fin M) (x y : Fin n → Fin M) :
    (Fin.cons i x : Fin (n+1) → Fin M) ⊔ Fin.cons j y = Fin.cons (i ⊔ j) (x ⊔ y) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem sum_cons {n : ℕ} (F : (Fin (n+1) → Fin M) → ℝ) :
    ∑ x, F x = ∑ i, ∑ x : Fin n → Fin M, F (Fin.cons i x) := by
  rw [← (Fin.consEquiv fun _ => Fin M).sum_comp, Fintype.sum_prod_type]
  rfl

theorem entropy_cons {n : ℕ} (f m : (Fin (n+1) → Fin M) → ℝ) :
    entropy f m = entropy (fun i => ∑ x, f (Fin.cons i x)) (fun i => ∑ x, m (Fin.cons i x)) +
      ∑ i, entropy (fun x => f (Fin.cons i x)) fun x => m (Fin.cons i x) := by
  rw [← entropy_prod (fun z : Fin M × (Fin n → Fin M) => f (Fin.cons z.1 z.2))
    fun z => m (Fin.cons z.1 z.2)]
  simp only [entropy, sum_cons, Fintype.sum_prod_type]

/-- A weight changes by a bounded factor when one site is moved. -/
def Flat {I : Type*} [DecidableEq I] (R : ℝ) (m : (I → Fin M) → ℝ) : Prop :=
  ∀ x i a, m (Function.update x i a) ≤ R * m x

theorem Flat.fibre {n : ℕ} {R : ℝ} {m : (Fin (n+1) → Fin M) → ℝ} (h : Flat R m) (i : Fin M) :
    Flat R fun x : Fin n → Fin M => m (Fin.cons i x) := by
  intro x k a
  have := h (Fin.cons i x) k.succ a
  rwa [← Fin.cons_update] at this

theorem Flat.marginal {n : ℕ} {R : ℝ} {m : (Fin (n+1) → Fin M) → ℝ} (h : Flat R m) (i j : Fin M) :
    ∑ x : Fin n → Fin M, m (Fin.cons i x) ≤ R * ∑ x : Fin n → Fin M, m (Fin.cons j x) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have := h (Fin.cons j x) 0 i
  rwa [Fin.update_cons_zero] at this

theorem compare_chain {R δ L : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (hL : 0 ≤ L) (n : ℕ) :
    ∀ {f g m k : (Fin n → Fin M) → ℝ}, (∀ x, 0 < f x) → (∀ x, 0 < g x) → (∀ x, 0 < m x) →
      (∀ x, 0 < k x) → (∀ x y, f x * g y ≤ f (x ⊓ y) * g (x ⊔ y)) → Flat R m → Flat R k →
      ∀ {Φ Ψ : (Fin n → Fin M) → ℝ},
        (∀ x y, x ≤ y → Ψ y ≤ Φ x + L * count (root R δ ^ 2) x y) →
        (∑ x, f x) * ∑ y, g y * Ψ y ≤ (∑ y, g y) * ∑ x, f x * Φ x +
          L * δ * ((∑ y, g y) * entropy f m + (∑ x, f x) * entropy g k) := by
  induction n with
  | zero =>
    intro f g m k hf hg _ _ _ _ _ Φ Ψ h
    have h0 := h default default le_rfl
    simp only [count, univ_eq_empty, sum_empty, mul_zero, add_zero] at h0
    simp only [univ_unique, sum_singleton, entropy, sub_self, mul_zero, add_zero]
    have := mul_le_mul_of_nonneg_left h0 (mul_nonneg (hf default).le (hg default).le)
    linarith
  | succ n ih =>
    intro f g m k hf hg hm hk hfg hmR hkR Φ Ψ h
    rcases isEmpty_or_nonempty (Fin M) with hE | hE
    · simp [entropy]
    let p (i : Fin M) := ∑ x : Fin n → Fin M, f (Fin.cons i x)
    let q (i : Fin M) := ∑ x : Fin n → Fin M, g (Fin.cons i x)
    let ef (i : Fin M) := entropy (fun x : Fin n → Fin M => f (Fin.cons i x)) fun x => m (Fin.cons i x)
    let eg (i : Fin M) := entropy (fun x : Fin n → Fin M => g (Fin.cons i x)) fun x => k (Fin.cons i x)
    let A (i : Fin M) := ∑ x : Fin n → Fin M, f (Fin.cons i x) * Φ (Fin.cons i x)
    let B (i : Fin M) := ∑ x : Fin n → Fin M, g (Fin.cons i x) * Ψ (Fin.cons i x)
    have hp (i) : 0 < p i := sum_pos (fun x _ => hf _) univ_nonempty
    have hq (i) : 0 < q i := sum_pos (fun x _ => hg _) univ_nonempty
    have hr (i j : Fin M) (hij : i ≤ j) : p j * q i ≤ p i * q j := by
      refine four_functions_theorem_univ (fun x : Fin n → Fin M => f (Fin.cons j x))
        (fun x => g (Fin.cons i x)) (fun x => f (Fin.cons i x)) (fun x => g (Fin.cons j x))
        (fun x => (hf _).le) (fun x => (hg _).le) (fun x => (hf _).le) (fun x => (hg _).le)
        fun x y => ?_
      have := hfg (Fin.cons j x) (Fin.cons i y)
      rwa [cons_inf, cons_sup, inf_eq_right.mpr hij, sup_eq_left.mpr hij] at this
    have hs := compare_site (p := p) (q := q) (m := fun i => ∑ x, m (Fin.cons i x))
      (n := fun i => ∑ x, k (Fin.cons i x)) (Φ := fun i => (A i + L * δ * ef i) / p i)
      (Ψ := fun i => (B i - L * δ * eg i) / q i) hδ hR hL hp hq
      (fun i => sum_pos (fun x _ => hm _) univ_nonempty)
      (fun i => sum_pos (fun x _ => hk _) univ_nonempty) hr hmR.marginal hkR.marginal
      fun i j hij => by
        set b : ℝ := if root R δ ^ 2 * (i.val + 1) < (j.val + 1 : ℝ) then L else 0 with hb
        have hi := ih (f := fun x => f (Fin.cons i x)) (g := fun x => g (Fin.cons j x))
          (m := fun x => m (Fin.cons i x)) (k := fun x => k (Fin.cons j x))
          (Φ := fun x => Φ (Fin.cons i x) + b) (Ψ := fun x => Ψ (Fin.cons j x))
          (fun x => hf _) (fun x => hg _) (fun x => hm _) (fun x => hk _) (fun x y => by
            have := hfg (Fin.cons i x) (Fin.cons j y)
            rwa [cons_inf, cons_sup, inf_eq_left.mpr hij, sup_eq_right.mpr hij] at this)
          (hmR.fibre i) (hkR.fibre j) fun x y hxy => by
            have := h (Fin.cons i x) (Fin.cons j y) (Fin.cons_le_cons.mpr ⟨hij,hxy⟩)
            rw [count_cons, mul_add, mul_ite, mul_one, mul_zero, ← hb] at this
            linarith
        simp only [mul_add, sum_add_distrib, ← sum_mul] at hi
        change p i * B j ≤ q j * A i + q j * (p i * b) + (L * δ * (q j * ef i) +
          L * δ * (p i * eg j)) at hi
        rw [div_add' _ _ _ (hp i).ne', div_le_div_iff₀ (hq j) (hp i)]
        linarith
    have e1 (i) : q i * ((B i - L * δ * eg i) / q i) = B i - L * δ * eg i :=
      mul_div_cancel₀ _ (hq i).ne'
    have e2 (i) : p i * ((A i + L * δ * ef i) / p i) = A i + L * δ * ef i :=
      mul_div_cancel₀ _ (hp i).ne'
    simp only [e1, e2, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
    rw [entropy_cons f m, entropy_cons g k, sum_cons f, sum_cons g, sum_cons fun x => g x * Ψ x,
      sum_cons fun x => f x * Φ x]
    change (∑ i, p i) * ∑ i, B i ≤ (∑ i, q i) * ∑ i, A i + L * δ * ((∑ i, q i) *
      (entropy p _ + ∑ i, ef i) + (∑ i, p i) * (entropy q _ + ∑ i, eg i))
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
