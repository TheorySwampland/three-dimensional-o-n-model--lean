module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Lower
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.Pi

/-! The bands of the coefficient of the drift are polynomials of half the squared
lengths, uniform-phase-diagram/arm/radial.md, lines 39–54 and 90–100. Odd powers of one
length disappear because the law of the direction of a new spin is even. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] [DecidableEq I] [DecidableEq P]
  {N : ℕ+} {a b : Fin N}

/-- Change the direction of the spin at one site. -/
def anti (j : I) (σ : I → Spin N) : I → Spin N := fun i =>
  rotateSpin (if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ (SpinSpace N))
    (σ i)

omit [Fintype I] in
theorem anti_apply (j : I) (σ : I → Spin N) (i : I) (k : Fin N) :
    (anti j σ i).val k = (if i = j then -1 else 1) * (σ i).val k := by
  change (if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ (SpinSpace N))
    (σ i).val k = _
  split_ifs <;> simp

theorem integral_anti (j : I) (F : (I → Spin N) → ℝ) :
    ∫ σ, F (anti j σ) ∂prior I N = ∫ σ, F σ ∂prior I N := by
  let g (i : I) := if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ (SpinSpace N)
  let U : (I → Spin N) ≃ₜ (I → Spin N) := Homeomorph.piCongrRight fun i => rotateSpin (g i)
  have hm : MeasurePreserving U (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun i => rotateSpin (g i)) (fun _ => rotateSpin_measurePreserving _)
  exact hm.integral_comp U.measurableEmbedding F

namespace Frame

variable (M : Frame I E P)

/-- The part of the force transverse to the new spin. -/
def swing (a : Fin N) (p : P) : Poly (I ⊕ P) N :=
  M.force a p a - X (Sum.inr p, a) * M.lean a p

omit [Fintype I] [Fintype E] [Fintype P] in
theorem lean_anti (a : Fin N) (p q : P) (σ : I ⊕ P → Spin N) : ev (M.lean a q) (anti (Sum.inr p) σ) =
    (if q = p then -1 else 1) * ev (M.lean a q) σ := by
  have h1 (i : I) (k : Fin N) : (anti (Sum.inr p : I ⊕ P) σ (Sum.inl i)).val k =
      (σ (Sum.inl i)).val k := by
    rw [anti_apply, ite_eq_right Sum.inl_ne_inr, one_mul]
  have h2 (k : Fin N) : (anti (Sum.inr p : I ⊕ P) σ (Sum.inr q)).val k =
      (if q = p then -1 else 1) * (σ (Sum.inr q)).val k := by
    rw [anti_apply]
    simp only [Sum.inr.injEq]
  simp only [lean_eq, ev_add, ev_mul, ev_C, ev_sum, ev_X, h1, h2, mul_assoc, ← Finset.mul_sum]
  ring

omit [Fintype I] [Fintype E] [Fintype P] in
theorem swing_anti (a : Fin N) (p q : P) (σ : I ⊕ P → Spin N) :
    ev (M.swing a q) (anti (Sum.inr p) σ) = ev (M.swing a q) σ := by
  have h1 (i : I) (k : Fin N) : (anti (Sum.inr p : I ⊕ P) σ (Sum.inl i)).val k =
      (σ (Sum.inl i)).val k := by
    rw [anti_apply, ite_eq_right Sum.inl_ne_inr, one_mul]
  have h2 : (anti (Sum.inr p : I ⊕ P) σ (Sum.inr q)).val a =
      (if q = p then -1 else 1) * (σ (Sum.inr q)).val a := by
    rw [anti_apply]
    simp only [Sum.inr.injEq]
  rw [swing, ev_sub, ev_sub, ev_mul, ev_mul, lean_anti, ev_X, ev_X, h2]
  congr 1
  · simp only [force, ite_eq_left, ev_add, ev_mul, ev_C, ev_X, h1]
  · split_ifs <;> ring

theorem base_anti (a : Fin N) (p : P) (σ : I ⊕ P → Spin N) :
    ev (M.action a 0) (anti (Sum.inr p) σ) = ev (M.action a 0) σ := by
  have h1 (i : I) (k : Fin N) : (anti (Sum.inr p : I ⊕ P) σ (Sum.inl i)).val k =
      (σ (Sum.inl i)).val k := by
    rw [anti_apply, ite_eq_right Sum.inl_ne_inr, one_mul]
  simp only [action, act, tail, head, bond, tilt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero, add_zero,
    ev_add, ev_sum, ev_mul, ev_C, ev_X, h1]

/-- The integral of one product of powers. -/
def coef (a : Fin N) (p : P) (k : Unit ⊕ (P ⊕ P) → ℕ) : ℝ :=
  ∫ σ, ev (M.swing a p) σ * (ev (M.action a 0) σ ^ k (Sum.inl ()) *
    ∏ q, ev (M.lean a q) σ ^ k (Sum.inr (Sum.inl q))) ∂prior (I ⊕ P) N

/-- Odd powers vanish. -/
theorem coef_eq_zero (a : Fin N) (p : P) {k : Unit ⊕ (P ⊕ P) → ℕ} {q : P}
    (h : Odd (k (Sum.inr (Sum.inl q)))) : M.coef a p k = 0 := by
  classical
  have h1 := integral_anti (Sum.inr q : I ⊕ P) fun σ => ev (M.swing a p) σ *
    (ev (M.action a 0) σ ^ k (Sum.inl ()) * ∏ q, ev (M.lean a q) σ ^ k (Sum.inr (Sum.inl q)))
  have h2 (σ : I ⊕ P → Spin N) : ∏ r, ev (M.lean a r) (anti (Sum.inr q) σ) ^
      k (Sum.inr (Sum.inl r)) = -∏ r, ev (M.lean a r) σ ^ k (Sum.inr (Sum.inl r)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ (fun r => ev (M.lean a r) σ ^ k (Sum.inr (Sum.inl r)))
        (Finset.mem_univ q), lean_anti, ite_eq_left rfl, neg_one_mul, h.neg_pow, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun r hr => by
      rw [lean_anti, ite_eq_right (Finset.ne_of_mem_erase hr), one_mul]
  simp only [swing_anti, base_anti, h2, mul_neg, integral_neg] at h1
  rw [coef]
  linarith only [h1]

/-- One product of powers as a polynomial of half the squared lengths. -/
def term (P : Type) [Fintype P] (k : Unit ⊕ (P ⊕ P) → ℕ) : MvPolynomial P ℝ :=
  ∏ q, ((C 2 * X q) ^ (k (Sum.inr (Sum.inl q)) / 2) * (-X q) ^ k (Sum.inr (Sum.inr q)))

/-- The band of order `D` without the factorial. -/
def layerPoly (a : Fin N) (p : P) (D : ℕ) : MvPolynomial P ℝ :=
  ∑ k ∈ Finset.piAntidiag Finset.univ D,
    C ((Nat.multinomial Finset.univ k : ℝ) * M.coef a p k) * term P k

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq P] in
theorem totalDegree_term {k : Unit ⊕ (P ⊕ P) → ℕ} {D : ℕ} (hk : ∑ i, k i = D) :
    (term P k).totalDegree ≤ D := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hk
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) ((le_of_eq Finset.sum_add_distrib).trans
    ((Nat.le_add_left _ _).trans_eq hk))
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_pow _ _).trans ?_
    have h1 : (C 2 * X q : MvPolynomial P ℝ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    calc _ ≤ k (Sum.inr (Sum.inl q)) / 2 * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ _ := by omega
  · refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X, mul_one]

omit [DecidableEq I] in
theorem totalDegree_layerPoly (a : Fin N) (p : P) (D : ℕ) :
    (M.layerPoly a p D).totalDegree ≤ D := by
  refine totalDegree_finsetSum_le fun k hk => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_term (Finset.mem_piAntidiag.mp hk).1

/-- The action with the Gaussian weight of the lengths. -/
def full (a : Fin N) (t : P → ℝ) : Poly (I ⊕ P) N := M.action a t + C (-∑ p, t p ^ 2 / 2)

omit [DecidableEq I] in
theorem val_layerPoly (a : Fin N) (p : P) (D : ℕ) (t : P → ℝ) :
    val (M.layerPoly a p D) t = ∫ σ, ev (M.swing a p * M.full a t ^ D) σ ∂prior (I ⊕ P) N := by
  classical
  let f (σ : I ⊕ P → Spin N) : Unit ⊕ (P ⊕ P) → ℝ := Sum.elim (fun _ => ev (M.action a 0) σ)
    (Sum.elim (fun q => t q * ev (M.lean a q) σ) fun q => -(t q ^ 2 / 2))
  have h1 (σ : I ⊕ P → Spin N) : ev (M.full a t) σ = ∑ i, f σ i := by
    rw [full, ev_add, ev_C, ev_action, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_neg_distrib]
    ring
  have h2 (k : Unit ⊕ (P ⊕ P) → ℕ) (σ : I ⊕ P → Spin N) : ev (M.swing a p) σ * ∏ i, f σ i ^ k i =
      (∏ q, (t q ^ k (Sum.inr (Sum.inl q)) * (-(t q ^ 2 / 2)) ^ k (Sum.inr (Sum.inr q)))) *
        (ev (M.swing a p) σ * (ev (M.action a 0) σ ^ k (Sum.inl ()) *
          ∏ q, ev (M.lean a q) σ ^ k (Sum.inr (Sum.inl q)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.prod_singleton, mul_pow,
      Finset.prod_mul_distrib, PUnit.default_eq_unit]
    ring
  have h3 (σ : I ⊕ P → Spin N) : ev (M.swing a p * M.full a t ^ D) σ =
      ∑ k ∈ Finset.piAntidiag Finset.univ D, (Nat.multinomial Finset.univ k : ℝ) *
        ((∏ q, (t q ^ k (Sum.inr (Sum.inl q)) * (-(t q ^ 2 / 2)) ^ k (Sum.inr (Sum.inr q)))) *
          (ev (M.swing a p) σ * (ev (M.action a 0) σ ^ k (Sum.inl ()) *
            ∏ q, ev (M.lean a q) σ ^ k (Sum.inr (Sum.inl q))))) := by
    rw [ev_mul, ev_pow, h1, Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← h2]; ring
  have hc (k : Unit ⊕ (P ⊕ P) → ℕ) : Continuous fun σ : I ⊕ P → Spin N => ev (M.swing a p) σ *
      (ev (M.action a 0) σ ^ k (Sum.inl ()) * ∏ q, ev (M.lean a q) σ ^ k (Sum.inr (Sum.inl q))) :=
    (continuous_ev _).mul (((continuous_ev _).pow _).mul
      (continuous_finsetProd _ fun q _ => (continuous_ev _).pow _))
  simp only [h3]
  rw [integral_finsetSum _ fun k _ => (((hc k).integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _).const_mul _, layerPoly, map_sum, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul, map_mul, ContinuousMap.mul_apply, val_apply, eval_C,
    mul_assoc]
  congr 1
  change M.coef a p k * _ = _ * M.coef a p k
  by_cases h : ∀ q, Even (k (Sum.inr (Sum.inl q)))
  · rw [mul_comm]
    congr 1
    rw [val_apply, term, map_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [map_mul, map_pow, map_neg, eval_C, eval_X]
    congr 1
    obtain ⟨m, hm⟩ := h q
    rw [hm, show (m + m) / 2 = m by omega, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← pow_mul, two_mul]
  · push Not at h
    obtain ⟨q, hq⟩ := h
    rw [M.coef_eq_zero a p hq, zero_mul, mul_zero]

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
