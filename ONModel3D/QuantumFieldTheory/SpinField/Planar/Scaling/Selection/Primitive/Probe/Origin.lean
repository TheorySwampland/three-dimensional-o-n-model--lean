module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Probe.Scale
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Basic

/-! For an invariant ideal it suffices to test formal arcs based at
the origin of both the coefficient and the direction variables.
Over a general field point, introducing a free dilation parameter
produces a prime through this origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe

open MvPolynomial Selection.Valuation

variable {ι β K : Type} {w : β → ℕ} {J : Ideal (PolynomialRing ι β)}

def origin (ι β : Type) : PolynomialRing ι β →ₐ[ℂ] ℂ :=
  { MvPowerSeries.constantCoeff.comp (eval (fun _ => 0)) with
    commutes' := fun c => by
      change MvPowerSeries.constantCoeff (eval (fun _ : β => 0)
        (C (algebraMap ℂ (MvPowerSeries ι ℂ) c))) = c
      rw [eval_C]
      exact MvPowerSeries.constantCoeff_C _ }

theorem dilate_one (w : β → ℕ) : dilate (ι := ι) w 1 = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · exact fun r => eval₂Hom_C _ _ _
  intro i
  rw [dilate,eval₂Hom_X',map_one,map_one,one_pow,one_mul,RingHom.id_apply]

theorem dilate_zero (hw : ∀ i, 0 < w i) :
    dilate (ι := ι) w 0 = C.comp (eval (fun _ => 0)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [dilate,eval₂Hom_C,RingHom.comp_apply,eval_C]
  intro i
  rw [dilate,eval₂Hom_X',map_zero,map_zero,zero_pow (hw i).ne',zero_mul,
    RingHom.comp_apply,eval_X,map_zero]

variable [Field K]

theorem prime_through_origin (hw : ∀ i, 0 < w i) (h : Invariant w J)
    (u : PolynomialRing ι β →+* K) (hu : J ≤ RingHom.ker u) :
    ∃ P : Ideal (PolynomialRing ι β), P.IsPrime ∧ J ≤ P ∧
      P ≤ RingHom.ker (origin ι β) ∧ P ≤ RingHom.ker u := by
  let ρ := u.comp C
  let e := ρ.comp (MvPowerSeries.C (R := ℂ))
  let T := eval₂Hom (Polynomial.C.comp ρ) fun i =>
    Polynomial.X ^ w i * Polynomial.C (u (X i))
  have ht (c : ℂ) : (Polynomial.evalRingHom (e c)).comp T = u.comp (dilate w c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,T,dilate,eval₂Hom_C,Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
      rfl
    intro i
    simp only [RingHom.comp_apply,T,dilate,eval₂Hom_X',map_mul,map_pow,Polynomial.coe_evalRingHom,
      Polynomial.eval_X,Polynomial.eval_C]
    rfl
  have he (x : PolynomialRing ι β) (hx : T x = 0) (c : ℂ) : u (dilate w c x) = 0 := by
    change (u.comp (dilate w c)) x = 0
    rw [← ht c,RingHom.comp_apply,hx,map_zero]
  refine ⟨RingHom.ker T,RingHom.ker_isPrime T,?_,?_,?_⟩
  · intro x hx
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective e.injective).mono
    rintro _ ⟨c,rfl⟩
    change ((Polynomial.evalRingHom (e c)).comp T) x = 0
    rw [ht]
    exact hu (h c hx)
  · intro x hx
    have hz := he x hx 0
    rw [dilate_zero hw,RingHom.comp_apply] at hz
    change MvPowerSeries.constantCoeff (eval (fun _ => 0) x) = 0
    by_contra hn
    have hi := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    exact ((hi.map C).map u).ne_zero hz
  intro x hx
  have hz := he x hx 1
  rw [dilate_one,RingHom.id_apply] at hz
  exact hz

theorem radical_iff_curve [Finite ι] [Finite β] (hw : ∀ i, 0 < w i) (h : Invariant w J)
    {q : PolynomialRing ι β} :
    q ∈ J.radical ↔ ∀ φ : PolynomialRing ι β →ₐ[ℂ] PowerSeries ℂ,
      (∀ x, PowerSeries.constantCoeff (φ x) = origin ι β x) →
      J ≤ RingHom.ker φ → φ q = 0 := by
  constructor
  · intro hx φ _ hφ
    exact ((Ideal.radical_mono hφ).trans_eq (RingHom.ker_isPrime φ).radical) hx
  intro ht
  apply radical_iff_field.mpr
  intro K _ u hu
  by_contra hq
  obtain ⟨P,hp,hj,ho,he⟩ := prime_through_origin hw h u hu
  obtain ⟨φ,hφ,hk,hne⟩ := curve_through (origin ι β) ho (q := q) (fun hh => hq (he hh))
  exact hne (ht φ hφ (hj.trans hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Probe
end
