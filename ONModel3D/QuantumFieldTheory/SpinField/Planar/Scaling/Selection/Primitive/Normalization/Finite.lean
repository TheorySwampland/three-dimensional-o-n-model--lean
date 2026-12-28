module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Unique
public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import Mathlib.RingTheory.AdjoinRoot

/-! Restriction of a finite map to one fewer variable when its kernel
contains a distinguished equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open MvPowerSeries IsLocalRing UniqueCFT.Rigidity.Approx
open scoped Polynomial

variable {A B : Type} [CommRing A] [CommRing B]

theorem finite_of_distinguished [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (f : PowerSeries A →+* B) (hf : f.Finite) {p : A[X]}
    (hp : p.IsDistinguishedAt (maximalIdeal A)) (hz : f p = 0) :
    (f.comp PowerSeries.C).Finite := by
  let I := Ideal.span ({(p : PowerSeries A)} : Set (PowerSeries A))
  have hI : I ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr hz
  let g := Ideal.Quotient.lift I f (fun _ h => hI h)
  have hg : g.Finite := RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk I) hf
  have hQ : Module.Finite A (PowerSeries A ⧸ I) := by
    have : Module.Finite A (A[X] ⧸ Ideal.span {p}) := hp.monic.finite_quotient
    exact Module.Finite.equiv hp.algEquivQuotient.toLinearEquiv
  exact hg.comp (RingHom.finite_algebraMap.mpr hQ)

variable {β : Type} [Finite β]

theorem finite_of_polynomial (f : MvPowerSeries (Option β) ℂ →+* B) (hf : f.Finite)
    {p : Polynomial (MvPowerSeries β ℂ)}
    (hp : p.IsDistinguishedAt (maximalIdeal (MvPowerSeries β ℂ))) (hz : f (fromPoly p) = 0) :
    (f.comp (rename some).toRingHom).Finite := by
  have := formal_complete β ℂ
  let e := (optionEquivLeft β ℂ).symm.toRingEquiv
  have he := finite_of_distinguished (f.comp e.toRingHom) (hf.comp e.finite) hp hz
  have h : (f.comp e.toRingHom).comp PowerSeries.C = f.comp (rename some).toRingHom := by
    apply RingHom.ext
    intro x
    change f ((optionEquivLeft β ℂ).symm (PowerSeries.C x)) = f (rename some x)
    rw [← optionEquivLeft_rename_some,AlgEquiv.symm_apply_apply]
  rwa [h] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
end
