module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Lower
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Kernel

/-! The visible action of a model with polynomial potentials. Matrix couplings of
norm at most the hidden coupling satisfy the bound on the second derivatives,
uniform-phase-diagram/center/sign.md, lines 97–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside ev_mul ev_X ev_add ev_sum ev_C visible_X)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a : Fin N}

/-- A polynomial in the visible coordinates of one site. -/
def site (a : Fin N) (i : I) (P : MvPolynomial {k : Fin N // k ≠ a} ℝ) : Poly I N :=
  rename (fun k => (i, k.val)) P

omit [Fintype I] in
theorem ev_site (i : I) (P : MvPolynomial {k : Fin N // k ≠ a} ℝ) (σ : I → Spin N) :
    ev (site a i P) σ = value P (view a (σ i)) := by
  rw [site, ev, eval_rename]
  rfl

omit [Fintype I] in
theorem site_visible (i : I) (P : MvPolynomial {k : Fin N // k ≠ a} ℝ) :
    site a i P ∈ visible I a a := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [site] using (visible I a a).algebraMap_mem c
  | add p q hp hq => simpa [site] using add_mem hp hq
  | mul_X p k hp => simpa [site] using mul_mem hp (visible_X k.2 k.2 i)

omit [Fintype I] in
theorem pderiv_site [DecidableEq I] (i j : I) (k : {k : Fin N // k ≠ a})
    (P : MvPolynomial {k : Fin N // k ≠ a} ℝ) :
    pderiv (i, k.val) (site a j P) = if i = j then site a j (pderiv k P) else 0 := by
  by_cases h : i = j
  · subst h
    have h : Function.Injective fun k : {k : Fin N // k ≠ a} => (i, k.val) :=
      fun _ _ h => Subtype.ext (congrArg Prod.snd h)
    rw [ite_eq_left rfl, site, site]
    exact pderiv_rename (R := ℝ) h k P
  · rw [ite_eq_right h, site]
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p l hp =>
      rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_coord]
      simp [Ne.symm h]

theorem sum_visible {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ k ∈ outside a a, f k = ∑ k : {k : Fin N // k ≠ a}, f k.val :=
  Finset.sum_subtype _ (fun k => by simp [mem_outside]) f

/-- The bilinear visible coupling as a polynomial. -/
def bilinear (a : Fin N) (m n : I) (L : View a →L[ℝ] View a) : Poly I N :=
  ∑ k : {k : Fin N // k ≠ a}, ∑ l : {k : Fin N // k ≠ a},
    C (L (EuclideanSpace.single l 1) k) * (X (m, k.val) * X (n, l.val))

theorem inner_matrix (L : View a →L[ℝ] View a) (x y : View a) :
    ⟪x, L y⟫_ℝ = ∑ k, ∑ l, L (EuclideanSpace.single l 1) k * (x k * y l) := by
  have hy : y = ∑ l, y l • EuclideanSpace.single l (1:ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hL (k : {k : Fin N // k ≠ a}) : L y k = ∑ l, y l * L (EuclideanSpace.single l 1) k := by
    conv_lhs => rw [hy, map_sum]
    simp [Finset.sum_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hL, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [Fintype I] in
theorem ev_bilinear (m n : I) (L : View a →L[ℝ] View a) (σ : I → Spin N) :
    ev (bilinear a m n L) σ = ⟪view a (σ m), L (view a (σ n))⟫_ℝ := by
  rw [inner_matrix]
  simp only [bilinear, ev_sum, ev_mul, ev_C, ev_X]
  rfl

omit [Fintype I] in
theorem bilinear_visible (m n : I) (L : View a →L[ℝ] View a) :
    bilinear a m n L ∈ visible I a a :=
  sum_mem fun k _ => sum_mem fun l _ => mul_mem ((visible I a a).algebraMap_mem _)
    (mul_mem (visible_X k.2 k.2 m) (visible_X l.2 l.2 n))

variable [DecidableEq I]

/-- The second derivatives of `p` tested with a table. -/
def hess (a : Fin N) (P : I → I → ℝ) (d : I → Fin N → ℝ) (σ : I → Spin N) (p : Poly I N) : ℝ :=
  ∑ i, ∑ k ∈ outside a a, ∑ j, P i j * (d i k * ∑ l ∈ outside a a, d j l *
    ev (pderiv (i, k) (pderiv (j, l) p)) σ)

variable {P : I → I → ℝ} {d : I → Fin N → ℝ} {σ : I → Spin N}

omit [DecidableEq I] in
theorem hess_add (p q : Poly I N) : hess a P d σ (p + q) = hess a P d σ p + hess a P d σ q := by
  simp only [hess, map_add, ev_add, mul_add, Finset.sum_add_distrib]

omit [DecidableEq I] in
theorem hess_C_mul (r : ℝ) (p : Poly I N) : hess a P d σ (C r * p) = r * hess a P d σ p := by
  simp only [hess, pderiv_C_mul, ev_mul, ev_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq I] in
theorem hess_sum {ι : Type*} (s : Finset ι) (p : ι → Poly I N) :
    hess a P d σ (∑ m ∈ s, p m) = ∑ m ∈ s, hess a P d σ (p m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hess, Projection.ev_zero]
  | insert m s hm ih => rw [Finset.sum_insert hm, Finset.sum_insert hm, hess_add, ih]

theorem sum_mark (m : I) {k : Fin N} (hk : k ∈ outside a a) (f : I → Fin N → ℝ) :
    ∑ i, ∑ l ∈ outside a a, f i l * (if m = i ∧ k = l then 1 else 0) = f m k := by
  rw [Finset.sum_eq_single m, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · exact fun h => (h hk).elim
  · intro i _ hi
    simp [hi.symm]
  · exact fun h => (h (Finset.mem_univ m)).elim

theorem hess_X (hP : ∀ i j, P i j = P j i) (m n : I) {k l : Fin N} (hk : k ∈ outside a a)
    (hl : l ∈ outside a a) :
    hess a P d σ (X (m, k) * X (n, l)) = 2 * P m n * (d m k * d n l) := by
  have h1 (i j : I) (k' l' : Fin N) : ev (pderiv (i, k') (pderiv (j, l') (X (m, k) * X (n, l) :
      Poly I N))) σ = (if m = i ∧ k = k' then 1 else 0) * (if n = j ∧ l = l' then 1 else 0) +
        (if n = i ∧ l = k' then 1 else 0) * (if m = j ∧ k = l' then 1 else 0) := by
    have h2 (q : Prop) [Decidable q] : pderiv (i, k') (if q then 1 else 0 : Poly I N) = 0 := by
      split_ifs <;> simp
    simp only [Derivation.leibniz, map_add, pderiv_coord, smul_eq_mul, h2, mul_zero, zero_add,
      ev_add, ev_mul]
    have h3 (q : Prop) [Decidable q] : ev (if q then 1 else 0 : Poly I N) σ =
        if q then 1 else 0 := by
      split_ifs <;> simp [Projection.ev_zero]
    simp only [h3]
    ring
  have h4 (i : I) (k' : Fin N) : ∑ j, P i j * (d i k' * ∑ l' ∈ outside a a, d j l' *
      ev (pderiv (i, k') (pderiv (j, l') (X (m, k) * X (n, l) : Poly I N))) σ) =
        P i n * d i k' * d n l * (if m = i ∧ k = k' then 1 else 0) +
          P i m * d i k' * d m k * (if n = i ∧ l = k' then 1 else 0) := by
    rw [← sum_mark (a := a) n hl fun j l' => P i j * d i k' * d j l',
      ← sum_mark (a := a) m hk fun j l' => P i j * d i k' * d j l', Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l' _ => by rw [h1]; ring
  simp only [hess, h4, Finset.sum_add_distrib]
  rw [sum_mark (a := a) m hk fun i k' => P i n * d i k' * d n l,
    sum_mark (a := a) n hl fun i k' => P i m * d i k' * d m k, hP n m]
  ring

theorem hess_site (m : I) (p : MvPolynomial {k : Fin N // k ≠ a} ℝ) :
    hess a P d σ (site a m p) = P m m * ∑ k : {k : Fin N // k ≠ a}, ∑ l : {k : Fin N // k ≠ a},
      d m k.val * d m l.val * value (pderiv k (pderiv l p)) (view a (σ m)) := by
  have h1 (i j : I) (k l : {k : Fin N // k ≠ a}) :
      ev (pderiv (i, k.val) (pderiv (j, l.val) (site a m p))) σ =
        if j = m then if i = m then value (pderiv k (pderiv l p)) (view a (σ m)) else 0 else 0 := by
    rw [pderiv_site]
    split_ifs with h2 h3
    · rw [pderiv_site, ite_eq_left h3, ev_site]
    · rw [pderiv_site, ite_eq_right h3, Projection.ev_zero]
    · rw [map_zero, Projection.ev_zero]
  simp only [hess, sum_visible, h1]
  rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (fun h => (h (Finset.mem_univ m)).elim),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single m (fun j _ hj => by simp [hj]) (fun h => (h (Finset.mem_univ m)).elim)]
  simp only [ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
