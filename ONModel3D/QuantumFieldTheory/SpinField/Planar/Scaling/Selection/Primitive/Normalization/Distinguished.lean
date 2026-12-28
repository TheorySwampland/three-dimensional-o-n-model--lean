module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

/-! A distinguished polynomial irreducible in the formal series ring
is already irreducible as a polynomial. A monic polynomial factor which
becomes a formal unit must have degree zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open IsLocalRing
open scoped Polynomial

variable {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] {p g h : A[X]}

private theorem factor_degree (hp : p.IsDistinguishedAt (maximalIdeal A))
    (hg : g.Monic) (hh : h.Monic) (he : g*h = p) (hu : IsUnit (g : PowerSeries A)) :
    g.natDegree = 0 := by
  let u := Ideal.Quotient.mk (maximalIdeal A)
  have eq : PowerSeries.map u (g : PowerSeries A) * PowerSeries.map u h =
      PowerSeries.X^p.natDegree := by
    rw [← map_mul,← Polynomial.coe_mul,he,← Polynomial.polynomial_map_coe,
      hp.map_eq_X_pow,Polynomial.coe_pow,Polynomial.coe_X]
  have hd : PowerSeries.X^p.natDegree ∣ PowerSeries.map u h :=
    (hu.map (PowerSeries.map u)).dvd_mul_left.mp (dvd_of_eq eq.symm)
  by_contra hn
  have hl : h.natDegree < p.natDegree := by
    rw [← he,Polynomial.natDegree_mul hg.ne_zero hh.ne_zero]
    exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero hn)
  have hz := PowerSeries.X_pow_dvd_iff.mp hd _ hl
  rw [PowerSeries.coeff_map,Polynomial.coeff_coe,hh.coeff_natDegree,map_one] at hz
  exact one_ne_zero hz

theorem irreducible (hp : p.IsDistinguishedAt (maximalIdeal A))
    (hi : Irreducible (p : PowerSeries A)) : Irreducible p := by
  apply hp.monic.irreducible_iff_natDegree.mpr
  constructor
  · rintro rfl
    exact hi.not_isUnit (by rw [Polynomial.coe_one]; exact isUnit_one)
  intro g h hg hh he
  have he' : (p : PowerSeries A) = (g : PowerSeries A) * h := by
    rw [← Polynomial.coe_mul,he]
  exact (hi.isUnit_or_isUnit he').imp (factor_degree hp hg hh he)
    (factor_degree hp hh hg ((mul_comm _ _).trans he))

theorem prime [UniqueFactorizationMonoid A] [IsAdicComplete (maximalIdeal A) A]
    (hp : p.IsDistinguishedAt (maximalIdeal A)) (hi : Irreducible (p : PowerSeries A)) :
    Prime (p : PowerSeries A) := by
  have h := Ideal.isPrime_span_singleton_of_prime ((irreducible hp hi).prime)
  apply (Ideal.span_singleton_prime hi.ne_zero).mp
  apply (Ideal.Quotient.isDomain_iff_prime _).mp
  exact hp.algEquivQuotient.toRingEquiv.isDomain_iff.mp inferInstance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
