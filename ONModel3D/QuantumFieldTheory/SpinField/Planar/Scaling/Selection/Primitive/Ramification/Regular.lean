module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Congruence
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Choose a regular direction by avoiding the zero locus of the
resultant of the primitive polynomial and its derivative. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open Polynomial Selection.Projection
open UniqueCFT.Rigidity.Approx (shear coeff_axis exists_regular)

variable {R K : Type} [CommRing R] [Field K]

theorem discriminant_ne_zero (p : Polynomial R) (g : R →+* K) (hg : Function.Injective g)
    (hs : (p.map g).Separable) : resultant p p.derivative ≠ 0 := by
  have h := resultant_ne_zero _ _ hs
  rw [derivative_map,natDegree_map_eq_of_injective hg,
    natDegree_map_eq_of_injective hg,resultant_map_map] at h
  exact fun hz => h (by rw [hz,map_zero])

theorem separable_of_regular (p : Polynomial R) (hp : p.Monic)
    (g : R →+* K) (hg : g (resultant p p.derivative) ≠ 0) : (p.map g).Separable := by
  change IsCoprime _ _
  rw [derivative_map,← isUnit_resultant_iff_isCoprime (hp.map _),isUnit_iff_ne_zero]
  have hd : (p.derivative.map g).natDegree ≤ p.derivative.natDegree := natDegree_map_le
  rw [← resultant_map_map,← hp.natDegree_map g,← Nat.add_sub_of_le hd,
    resultant_add_right_deg _ _ _ _ _ le_rfl] at hg
  exact right_ne_zero_of_mul hg

variable {β : Type} [Fintype β]

theorem regular_axis (p : Polynomial (Formal (Option β))) (hp : p.Monic)
    (hr : resultant p p.derivative ≠ 0) :
    ∃ m : β → ℕ, (((p.map (shear m).toAlgHom.toRingHom).map
      (base β).toRingHom).map (algebraMap Disc (FractionRing Disc))).Separable := by
  obtain ⟨m,n,h,_⟩ := exists_regular hr
  refine ⟨m,?_⟩
  rw [map_map,map_map]
  apply separable_of_regular p hp
  change algebraMap Disc (FractionRing Disc)
    (UniqueCFT.Rigidity.Approx.axis β (shear m (resultant p p.derivative))) ≠ 0
  rw [Ne,map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  intro hz
  rw [← coeff_axis,hz,map_zero] at h
  exact h rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
