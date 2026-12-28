module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Chain
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! The finite transverse test is membership of finitely many
coefficient polynomials in a radical ideal. This includes all prime
centers of the coefficient ring and all choices of velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open MvPolynomial

variable {ι : Type} [Fintype ι] {n m : ℕ}

abbrev Direction (ι : Type) (n : ℕ) := MvPolynomial (ι × Fin n) (MvPowerSeries ι ℂ)

def velocity (n : ℕ) (i : ι) (j : ℕ) : Direction ι n :=
  if h : j < n then X (i,⟨j,h⟩) else 0

def coefficientPolynomial (n m : ℕ) (p : MvPowerSeries ι ℂ) : Direction ι n :=
  term C (velocity n) m p

/-- The ideal of all equations through the prescribed order, including
the zeroth-order equations at the center. -/
def equations (F : ι → MvPowerSeries ι ℂ) (n : ℕ) : Ideal (Direction ι n) :=
  Ideal.span {q | ∃ i, ∃ m ≤ n, q = coefficientPolynomial n m (F i)}

variable {K : Type} [Field K]

theorem specialize (u : Direction ι n →+* K) (ρ : MvPowerSeries ι ℂ →+* K)
    (v : ι → PowerSeries K) (hc : ∀ p, u (C p) = ρ p)
    (hv : ∀ i j, j < n → u (velocity n i j) = PowerSeries.coeff j (v i))
    (hm : m ≤ n) (p : MvPowerSeries ι ℂ) :
    u (coefficientPolynomial n m p) = PowerSeries.coeff m (expand ρ v p) := by
  rw [coeff_expand,coefficientPolynomial]
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    cases m with
    | zero => rw [term,term,hc]
    | succ m =>
      rw [term,map_mul,hc,term,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul,ih _ j.isLt (j.isLt.le.trans hm),
        hv _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hm)]

variable {F : ι → MvPowerSeries ι ℂ} {x : MvPowerSeries ι ℂ}

private theorem field_map_of_prime {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] :
    ∃ (K : Type) (_ : Field K) (u : R →+* K), ∀ q, u q = 0 ↔ q ∈ P := by
  let K := FractionRing (R ⧸ P)
  refine ⟨K,inferInstance,(algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P),?_⟩
  intro q
  rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem mem_test_iff_radical :
    x ∈ test F n ↔ ∀ m ≤ n, coefficientPolynomial n m x ∈ (equations F n).radical := by
  rw [mem_test_iff]
  constructor
  · intro hx m hm
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro P ⟨hP,hprime⟩
    obtain ⟨K,k,u,hu⟩ := field_map_of_prime P
    let ρ := u.comp C
    have : CharZero K := charZero_of_injective_ringHom
      (ρ.comp (MvPowerSeries.C (R := ℂ))).injective
    let v (i : ι) := PowerSeries.mk fun j => u (velocity n i j)
    have spec (j : ℕ) (hj : j ≤ n) :=
      specialize u ρ v (fun _ => rfl) (fun i k _ => (PowerSeries.coeff_mk k (fun j => u (velocity n i j))).symm) hj
    rw [← hu,spec m hm]
    refine hx K ρ v ?_ m hm
    intro i j hj
    rw [← spec j hj,hu]
    exact hP (Ideal.subset_span ⟨i,j,hj,rfl⟩)
  intro hx K _ _ ρ v hf j hj
  let u := eval₂Hom ρ (fun p : ι × Fin n => PowerSeries.coeff p.2.val (v p.1))
  have hv (i : ι) (k : ℕ) (hk : k < n) : u (velocity n i k) = PowerSeries.coeff k (v i) := by
    rw [velocity,dite_eq_left hk,show u = eval₂Hom ρ _ from rfl,eval₂Hom_X']
  have spec (m : ℕ) (hm : m ≤ n) := specialize u ρ v (eval₂Hom_C _ _) hv hm
  have he : equations F n ≤ RingHom.ker u := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,m,hm,rfl⟩
    exact (spec m hm _).trans (hf i m hm)
  have hr : (equations F n).radical ≤ RingHom.ker u :=
    (Ideal.radical_mono he).trans_eq (RingHom.ker_isPrime u).radical
  rw [← spec j hj]
  exact hr (hx j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
