module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step

/-! The full-lattice translation representation with the same pullback
convention as the integer-time transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Thermal.Bond (shift_preserves)
open Scaling.Equator.Loop.Time.Light.Plane (timeTranslate)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

def bulkTranslate (b : Site) : Lp ℂ 2 ν.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserves hν b)

theorem bulkTranslate_ae (b : Site) (x : Lp ℂ 2 ν.toMeasure) :
    ⇑(bulkTranslate hν b x) =ᵐ[ν.toMeasure] x ∘ shift b :=
  Lp.coeFn_compMeasurePreserving x (shift_preserves hν b)

theorem bulkTranslate_time (m : ℤ) : bulkTranslate hν (Pi.single 0 m) = timeTranslate hν m := rfl

@[simp] theorem bulkTranslate_zero (x : Lp ℂ 2 ν.toMeasure) :
    bulkTranslate hν 0 x = x := by
  apply Lp.ext
  refine (bulkTranslate_ae hν 0 x).trans (.of_forall fun σ => congrArg x ?_)
  funext j
  simp [shift]

theorem bulkTranslate_add (b c : Site) (x : Lp ℂ 2 ν.toMeasure) :
    bulkTranslate hν b (bulkTranslate hν c x) = bulkTranslate hν (b+c) x := by
  have hs : shift (N := 2) c ∘ shift b = shift (b+c) := by
    funext σ j
    change σ (b + (c + j)) = σ ((b+c) + j)
    rw [add_assoc]
  have hp := shift_preserves hν b
  apply Lp.ext
  refine (bulkTranslate_ae hν b _).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (bulkTranslate_ae hν c x)).trans ?_)
  rw [Function.comp_assoc,hs]
  exact (bulkTranslate_ae hν (b+c) x).symm

theorem bulkTranslate_inner (b : Site) (x y : Lp ℂ 2 ν.toMeasure) :
    inner ℂ (bulkTranslate hν b x) y = inner ℂ x (bulkTranslate hν (-b) y) := by
  have h := (bulkTranslate hν b).inner_map_map x (bulkTranslate hν (-b) y)
  rwa [bulkTranslate_add,add_neg_cancel,bulkTranslate_zero] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
