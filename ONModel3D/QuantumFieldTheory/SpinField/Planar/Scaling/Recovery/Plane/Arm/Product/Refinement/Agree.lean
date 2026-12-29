module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Cuts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Transport

/-! The action of the old individual side records on physical space
determines the change of coordinates for every bounded multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped Classical

variable {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
  [MeasurableSpace C'] [MeasurableSpace X']
  {q : Chart I C X} {q' : Chart I' C' X'} {J : I → Set I'}

variable [Fintype I] [Fintype I']
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {j : E →ₗᵢ[ℂ] H}

namespace Records

variable (r : Records q q' J) (e : Coordinates q Ω j) (e' : Coordinates q' Ω j)

def Sides : Prop :=
  ∀ (i : I) (s : Set (C × X)) (hs : MeasurableSet s),
    e.U.conjStarAlgEquiv (q.side i s hs) =
      e'.U.conjStarAlgEquiv (cut q'.law ((fun z => ((r.map z).1, (r.map z).2 i)) ⁻¹' s)
        (((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).comp
          r.measurable_map) hs))

private abbrev shift : q.space →L[ℂ] q'.space :=
    (e.U.trans e'.U.symm).toLinearIsometry.toContinuousLinearMap

private theorem same (A : q.space →L[ℂ] q.space) (B : q'.space →L[ℂ] q'.space) :
    e.U.conjStarAlgEquiv A = e'.U.conjStarAlgEquiv B ↔
      (shift e e').comp A = B.comp (shift e e') := by
  constructor
  · intro h
    ext1 x
    have hh := DFunLike.congr_fun h (e.U x)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.U.symm_apply_apply] at hh
    change e'.U.symm (e.U (A x)) = B (e'.U.symm (e.U x))
    rw [hh, e'.U.symm_apply_apply]
  · intro h
    ext1 y
    apply e'.U.symm.injective
    have hh := DFunLike.congr_fun h (e.U.symm y)
    change e'.U.symm (e.U (A (e.U.symm y))) = B (e'.U.symm (e.U (e.U.symm y))) at hh
    rw [e.U.apply_symm_apply] at hh
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e'.U.symm_apply_apply]
    exact hh

theorem cuts_of_sides [Nonempty I] (h : r.Sides e e') : r.Cuts e e' := by
  intro S hs
  rw [same]
  exact q.intertwine_all q'.law r.map r.measurable_map _ (fun i s ht =>
    (same e e' _ _).mp (h i s ht)) S hs

theorem agrees (h : r.Cuts e e') : r.Agrees e e' := by
  intro f hf hb
  rw [same]
  exact transport_multiplier q.law q'.law r.map r.measurable_map _ (fun s ht =>
    (same e e' _ _).mp (h s ht)) f hf hb

theorem refine_of_sides [Nonempty I] (h : r.Sides e e') (ho : r.Outer) :
    ∃ R : Refinement q q' J, R.toRecords = r ∧ R.Agrees e e' := by
  have hc := r.cuts_of_sides e e' h
  exact ⟨r.refined e e' hc ho, rfl, r.agrees e e' hc⟩

end Records

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
