module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Valuation.Polynomial

/-! The transverse coefficient polynomials give an actual algebra map
on a formal arc. Its constant term is the original arc and its derivative
on coordinates is the prescribed polynomial velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Selection.Valuation

variable {ι : Type} [Fintype ι] {n : ℕ}

def speed (v : ι × Fin n → Series) (i : ι) : Plane :=
  PowerSeries.mk fun j => if h : j < n then v (i,⟨j,h⟩) else 0

private theorem field_path {K : Type} [Field K] [CharZero K]
    (u : Direction ι n →+* K) (ρ : MvPowerSeries ι ℂ →+* K)
    (w : ι → PowerSeries K) (hc : ∀ x, u (MvPolynomial.C x) = ρ x)
    (hw : ∀ i j, u (velocity n i j) = coeff j (w i))
    (m : ℕ) (p : MvPowerSeries ι ℂ) :
    u (coefficientPolynomial n m p) = coeff m (expansion ρ w p) := by
  change _ = coeff m (expand ρ w p)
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
      rw [map_mul,ih _ j.isLt,hw]

private theorem derivative_field {K : Type} [Field K] [CharZero K]
    (ρ : MvPowerSeries ι ℂ →+* K) (w : ι → PowerSeries K) (i : ι) :
    derivative (expansion ρ w (MvPowerSeries.X i)) = w i := by
  change derivative (expand ρ w (MvPowerSeries.X i)) = _
  rw [derivative_expand,Finset.sum_eq_single i]
  · rw [MvPowerSeries.pderiv_X_self]
    change expansion ρ w 1 * w i = _
    rw [map_one,one_mul]
  · intro j _ hj
    rw [MvPowerSeries.pderiv_X_of_ne hj.symm,expand_zero,zero_mul]
  exact fun h => False.elim (h (Finset.mem_univ _))

theorem path (a : MvPowerSeries ι ℂ →ₐ[ℂ] Series) (v : ι × Fin n → Series) :
    ∃ A : MvPowerSeries ι ℂ →ₐ[ℂ] Plane,
      (∀ p, constantCoeff (A p) = a p) ∧
      (∀ i, derivative (A (MvPowerSeries.X i)) = speed v i) ∧
      ∀ p m, coeff m (A p) =
        MvPolynomial.eval₂Hom a.toRingHom v (coefficientPolynomial n m p) := by
  let K := FractionRing Series
  let e := algebraMap Series K
  have hi : Function.Injective e := IsFractionRing.injective _ _
  have : CharZero K := charZero_of_injective_ringHom
    (e.comp (PowerSeries.C (R := ℂ))).injective
  let u := MvPolynomial.eval₂Hom a.toRingHom v
  let ρ := e.comp a.toRingHom
  let w (i : ι) := map e (speed v i)
  let f (p : MvPowerSeries ι ℂ) : Plane :=
    PowerSeries.mk fun m => u (coefficientPolynomial n m p)
  have hw (i : ι) (j : ℕ) : (e.comp u) (velocity n i j) = coeff j (w i) := by
    simp only [RingHom.comp_apply,w,speed,coeff_map,coeff_mk,velocity]
    split
    · rw [show u = MvPolynomial.eval₂Hom a.toRingHom v from rfl,MvPolynomial.eval₂Hom_X']
    rw [map_zero]
  have he (p : MvPowerSeries ι ℂ) : map e (f p) = expansion ρ w p := by
    ext m
    rw [coeff_map,show coeff m (f p) = _ from coeff_mk _ _]
    exact field_path (e.comp u) ρ w (fun x => congrArg e (MvPolynomial.eval₂Hom_C _ _ x)) hw m p
  have hin := PowerSeries.map_injective e hi
  have hc (c : ℂ) : f (algebraMap ℂ (MvPowerSeries ι ℂ) c) = algebraMap ℂ Plane c := by
    apply hin
    rw [he,PowerSeries.algebraMap_apply (A := Series),map_C]
    change expand ρ w (MvPowerSeries.C c) = _
    apply derivative.ext
    · simp only [derivative_expand,MvPowerSeries.pderiv_C,expand_zero,zero_mul,
        Finset.sum_const_zero,derivative_C]
    rw [constant_expand,constantCoeff_C]
    exact congrArg e (a.commutes c)
  let A : MvPowerSeries ι ℂ →ₐ[ℂ] Plane :=
    { toFun := f
      map_zero' := hin (by rw [he,map_zero,map_zero])
      map_one' := hin (by rw [he,map_one,map_one])
      map_add' := fun p q => hin (by rw [he,map_add,map_add,he,he])
      map_mul' := fun p q => hin (by rw [he,map_mul,map_mul,he,he])
      commutes' := hc }
  refine ⟨A,fun p => ?_,fun i => ?_,fun p m =>
    coeff_mk m (fun j => u (coefficientPolynomial n j p))⟩
  · change constantCoeff (f p) = a p
    unfold f
    rw [constantCoeff_mk,coefficientPolynomial,term]
    exact MvPolynomial.eval₂Hom_C _ _ _
  apply hin
  change map e (derivative (f (MvPowerSeries.X i))) = w i
  rw [← derivative_field ρ w i,← he]
  ext m
  rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]

omit [Fintype ι] in
theorem local_diagonal (a : MvPowerSeries ι ℂ →ₐ[ℂ] Series) (ha : IsLocalHom a)
    (A : MvPowerSeries ι ℂ →ₐ[ℂ] Plane) (hA : ∀ p, constantCoeff (A p) = a p)
    (N : ℕ) (c : ℂ) : IsLocalHom ((diagonal N c).comp A) := by
  constructor
  intro p hp
  apply isUnit_of_map_unit a p
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hc := hp.map constantCoeff
  rw [AlgHom.comp_apply,constant_diagonal,hA] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
