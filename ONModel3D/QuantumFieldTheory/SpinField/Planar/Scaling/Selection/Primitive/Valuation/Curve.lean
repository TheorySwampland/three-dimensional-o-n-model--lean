module

public import UniqueCFT.Analysis.Rigidity.Gradient.DVR
public import Mathlib.RingTheory.PowerSeries.Inverse
import all UniqueCFT.Analysis.Rigidity.Arc.Curve

/-! Keep a given numerator nonzero under a local map into a discrete
valuation ring. The residue field at the center is allowed to vary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open IsLocalRing UniqueCFT.Rigidity

variable {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

private theorem curve_quotient (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (I : Ideal A) (_ : I.IsPrime) (_ : IsLocalRing (A ⧸ I)),
      Ring.DimensionLEOne (A ⧸ I) ∧ IsLocalHom (Ideal.Quotient.mk I) ∧
      Ideal.Quotient.mk I x ≠ 0 ∧ ¬ IsUnit (Ideal.Quotient.mk I x) := by
  obtain ⟨I,⟨hi,he⟩,hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) {J : Ideal A | J.IsPrime ∧ x ∉ J}
      ⟨⊥,inferInstance,fun hz => hx (Ideal.mem_bot.mp hz)⟩
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hl := IsLocalRing.of_surjective' f hs
  have hf := IsLocalHom.of_surjective f hs
  have hz : f x ≠ 0 := fun e => he (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hu : ¬ IsUnit (f x) := fun e => hn (isUnit_of_map_unit f _ e)
  refine ⟨I,hi,hl,Arc.dimension_of_common hz hu ?_,hf,hz,hu⟩
  intro P hp hp'
  by_contra hbad
  have hle : I ≤ P.comap f := Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap f)
  refine hmax (P.comap f) ⟨hp.comap f,hbad⟩ (hle.lt_of_not_ge ?_)
  intro h
  have hb : Ideal.map f (P.comap f) = ⊥ := (Ideal.map_eq_bot_iff_le_ker f).mpr
    (h.trans Ideal.mk_ker.symm.le)
  exact hp' ((Ideal.map_comap_of_surjective f hs P).symm.trans hb)

/-- The map may have a kernel. Its locality and survival of one specified
element are all that is needed for the finite detection argument. -/
theorem local_curve (x : A) (hx : x ≠ 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (u : A →+* B), IsLocalHom u ∧ u x ≠ 0 := by
  by_cases hu : IsUnit x
  · let u := (PowerSeries.C (R := ResidueField A)).comp (residue A)
    refine ⟨PowerSeries (ResidueField A),inferInstance,inferInstance,inferInstance,
      u,⟨?_⟩,(hu.map u).ne_zero⟩
    intro y hy
    apply (residue_ne_zero_iff_isUnit y).mp
    intro hz
    exact hy.ne_zero (by rw [show u y = PowerSeries.C (residue A y) from rfl,hz,map_zero])
  obtain ⟨I,hi,hl,hd,hf,hz,hn⟩ := curve_quotient x hx hu
  obtain ⟨B,b,hB,hD,v,hv,hv'⟩ := Gradient.local_dvr _ hz hn
  let J := Ideal.comap v (maximalIdeal B)
  have hp : J.IsPrime := Ideal.comap_isPrime v _
  have hne : J ≠ ⊥ := J.ne_bot_iff.mpr ⟨_,hv',hz⟩
  have he : J = maximalIdeal (A ⧸ I) :=
    eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hne hp)
  have hc : IsLocalHom v := by
    constructor
    intro y hy
    by_contra h
    exact (show y ∈ J from he.symm ▸ (show y ∈ maximalIdeal (A ⧸ I) from h)) hy
  exact ⟨B,b,hB,hD,v.comp (Ideal.Quotient.mk I),⟨fun y h =>
    isUnit_of_map_unit (Ideal.Quotient.mk I) y (isUnit_of_map_unit v _ h)⟩,
    (map_ne_zero_iff _ hv).mpr hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
