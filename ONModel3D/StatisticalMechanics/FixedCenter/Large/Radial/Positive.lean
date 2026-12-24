module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Parts
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip

/-! Polynomials with nonnegative coefficients have nonnegative weighted integrals
over products of spheres, and the exponential series can be cut from below,
uniform-phase-diagram/arm/radial.md, lines 109–120. This is the first Griffiths
inequality for all coordinates together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {N : ℕ+}

/-- Polynomials with nonnegative coefficients. -/
def Positive {ι : Type*} (p : MvPolynomial ι ℝ) : Prop := ∀ m, 0 ≤ p.coeff m

section Algebra

variable {ι : Type*} {p q : MvPolynomial ι ℝ}

theorem Positive.add (hp : Positive p) (hq : Positive q) : Positive (p + q) := fun m => by
  exact add_nonneg (hp m) (hq m)

theorem Positive.mul (hp : Positive p) (hq : Positive q) : Positive (p * q) := fun m => by
  classical
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem positive_zero : Positive (0 : MvPolynomial ι ℝ) := fun _ => le_refl (0 : ℝ)

theorem positive_C {c : ℝ} (hc : 0 ≤ c) : Positive (C c : MvPolynomial ι ℝ) := fun m => by
  classical
  rw [coeff_C]
  split_ifs <;> simp [hc]

theorem positive_one : Positive (1 : MvPolynomial ι ℝ) := by
  simpa using positive_C (ι := ι) zero_le_one

theorem positive_X (i : ι) : Positive (X i : MvPolynomial ι ℝ) := fun m => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

theorem Positive.pow (hp : Positive p) (n : ℕ) : Positive (p ^ n) := by
  induction n with
  | zero => simpa using positive_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hp

theorem Positive.sum {κ : Type*} {s : Finset κ} {f : κ → MvPolynomial ι ℝ}
    (h : ∀ k ∈ s, Positive (f k)) : Positive (∑ k ∈ s, f k) := fun m => by
  rw [coeff_sum]
  exact Finset.sum_nonneg fun k hk => h k hk m

end Algebra

theorem integral_monomial_nonneg (m : I × Fin N →₀ ℕ) :
    0 ≤ ∫ σ, ev (monomial m 1) σ ∂prior I N := by
  classical
  by_cases h : ∀ x, Even (m x)
  · refine integral_nonneg fun σ => ?_
    simp only [ev_monomial]
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => (h (i, k)).pow_nonneg _
  · push Not at h
    obtain ⟨⟨j, l⟩, h⟩ := h
    let ε : I → ℤˣ := Pi.mulSingle j (-1)
    have hs (σ : I → Spin N) : ev (monomial m 1) (Sign.flip l ε σ) = -ev (monomial m 1) σ := by
      rw [ev_monomial, ev_monomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase _ (fun i => ∏ k, (σ i).val k ^ m (i, k)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun k => (σ j).val k ^ m (j, k)) (Finset.mem_univ l)]
      have h1 : (Sign.flip l ε σ j).val l = -(σ j).val l := by
        rw [Sign.flip_hidden]
        simp [ε, Sign.unit]
      have h2 : ∏ k ∈ Finset.univ.erase l, (Sign.flip l ε σ j).val k ^ m (j, k) =
          ∏ k ∈ Finset.univ.erase l, (σ j).val k ^ m (j, k) :=
        Finset.prod_congr rfl fun k hk => by rw [Sign.flip_other _ _ _ (Finset.ne_of_mem_erase hk)]
      have h3 : ∏ i ∈ Finset.univ.erase j, ∏ k, (Sign.flip l ε σ i).val k ^ m (i, k) =
          ∏ i ∈ Finset.univ.erase j, ∏ k, (σ i).val k ^ m (i, k) := by
        refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun k _ => ?_
        have hi' : ε i = 1 := Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi) _
        by_cases hk : k = l
        · subst hk
          rw [Sign.flip_hidden, hi', Sign.unit_one, one_mul]
        · rw [Sign.flip_other _ _ _ hk]
      rw [h1, h2, h3, h.neg_pow]
      ring
    have hi := Sign.integral_flip (a := l) ε (ev (monomial m 1) : (I → Spin N) → ℝ)
    simp only [hs, integral_neg] at hi
    linarith only [hi]

theorem integral_ev_nonneg {p : Poly I N} (hp : Positive p) : 0 ≤ ∫ σ, ev p σ ∂prior I N := by
  have he : p = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℝ) := by
    conv_lhs => rw [← support_sum_monomial_coeff p]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  simp only [ev_sum, ev_smul]
  rw [integral_finsetSum _ fun m _ => (integrable_ev _).const_mul _]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [integral_const_mul]
  exact mul_nonneg (hp m) (integral_monomial_nonneg m)

/-- The series of the exponential weight under the integral. -/
theorem hasSum_total (S T p : Poly I N) :
    HasSum (fun D : ℕ => (D.factorial : ℝ)⁻¹ * total S (p * T ^ D)) (total (S + T) p) := by
  let L : C(I → Spin N, ℝ) →L[ℝ] ℝ := (innerSL ℝ (lift (evC p * Projection.weight S))).comp lift
  have hL (F : C(I → Spin N, ℝ)) : L F = ∫ σ, ev p σ * Real.exp (ev S σ) * F σ ∂prior I N :=
    inner_lift _ _
  have h := L.hasSum (hasSum_weight T)
  have h1 : L (Projection.weight T) = total (S + T) p := by
    rw [hL, total]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [weight_apply, ev_add, Real.exp_add]
    ring
  rw [h1] at h
  refine h.congr_fun fun D => ?_
  rw [map_smul, hL, smul_eq_mul, total]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [ContinuousMap.pow_apply, evC_apply, ev_mul, ev_pow]
  ring

theorem total_zero_action (p : Poly I N) : total 0 p = ∫ σ, ev p σ ∂prior I N := by
  simp [total]

theorem total_nonneg {S p : Poly I N} (hS : Positive S) (hp : Positive p) : 0 ≤ total S p := by
  have h := hasSum_total 0 S p
  rw [zero_add] at h
  refine h.nonneg fun D => mul_nonneg (by positivity) ?_
  rw [total_zero_action]
  exact integral_ev_nonneg (hp.mul (hS.pow D))

/-- Partial sums of the series bound the integral from below. -/
theorem sum_total_le {S T p : Poly I N} (hS : Positive S) (hT : Positive T) (hp : Positive p)
    (s : Finset ℕ) :
    ∑ D ∈ s, (D.factorial : ℝ)⁻¹ * total S (p * T ^ D) ≤ total (S + T) p :=
  sum_le_hasSum s (fun D _ => mul_nonneg (by positivity) (total_nonneg hS (hp.mul (hT.pow D))))
    (hasSum_total S T p)

theorem total_mono {S T p : Poly I N} (hS : Positive S) (hT : Positive T) (hp : Positive p) :
    total S p ≤ total (S + T) p := by
  simpa using sum_total_le hS hT hp {0}


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
