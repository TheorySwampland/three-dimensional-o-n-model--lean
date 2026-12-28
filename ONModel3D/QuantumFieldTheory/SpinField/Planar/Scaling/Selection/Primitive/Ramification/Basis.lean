module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Algebraic.Integral

/-! A finite separable extension of a fraction field has an integral
primitive generator. Integrally closedness then gives the same monic
minimal equation over the base. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open IntermediateField

variable (S K L : Type) [CommRing S] [IsDomain S] [Field K] [Algebra S K]
    [IsFractionRing S K] [Field L] [Algebra S L] [Algebra K L]
    [IsScalarTower S K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem integral_basis : ∃ b : PowerBasis K L, IsIntegral S b.gen := by
  have : Algebra.IsAlgebraic S L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K L)
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K L
  obtain ⟨s,hs,hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := S) x).exists_integral_multiple
  have h : K⟮s • x⟯ = ⊤ := by
    rw [Algebra.smul_def,mul_comm,IsScalarTower.algebraMap_apply S K L,
      adjoin_simple_mul_algebraMap _ _ ((map_eq_zero_iff _ (IsFractionRing.injective S K)).not.mpr hs)]
    exact hx
  refine ⟨(adjoin.powerBasis (Algebra.IsSeparable.isIntegral K (s • x))).map
    ((equivOfEq h).trans topEquiv),?_⟩
  rw [PowerBasis.map_gen,adjoin.powerBasis_gen]
  exact hi

theorem primitive_equation [IsIntegrallyClosed S] :
    ∃ (b : PowerBasis K L) (p : Polynomial S), p.Monic ∧
      p.map (algebraMap S K) = minpoly K b.gen ∧
      (p.map (algebraMap S K)).Separable ∧ p.natDegree = Module.finrank K L := by
  obtain ⟨b,hb⟩ := integral_basis S K L
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' K hb
  refine ⟨b,minpoly S b.gen,minpoly.monic hb,h.symm,?_,?_⟩
  · rw [← h]
    exact Algebra.IsSeparable.isSeparable K _
  rw [← (minpoly.monic hb).natDegree_map (algebraMap S K),← h,
    PowerBasis.natDegree_minpoly,PowerBasis.finrank]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
