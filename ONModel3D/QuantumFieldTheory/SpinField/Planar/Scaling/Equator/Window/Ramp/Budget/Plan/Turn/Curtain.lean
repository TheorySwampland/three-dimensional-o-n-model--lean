module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Bound

/-! Adding a local true screen after arbitrary private readings cannot
cost more than the original information of the entire region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale UniqueCFT.Entropy StatisticalMechanics
open Trial.Magnetic (Entry Inside old localH)
open NonGaussian (betaChi)

variable {μ : State} {X : ℝ} {V W P Q : Finset Site} {D : Finset Label}
    {B : Finset Entry}

theorem curtain (hμ : ResamplesWindow betaChi V μ) (hp : Disjoint P W)
    (hb : Inside W B) (hq : Q ⊆ W) :
    cmi (localH μ X V) (old (truth P)) (old D ∪ B) (old (truth Q)) ≤
      cmi (Shell.H μ X V) (truth P) D (truth W) := by
  have hd : Disjoint (old (truth P)) B := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj'
    exact disjoint_left.mp hp hx (hb _ hj (mem_singleton_self _))
  rw [← Trial.Magnetic.local_cmi_old]
  apply process (Trial.Magnetic.submodular hμ X) (Trial.Magnetic.old_disjoint
    (truth_disjoint hp)) hd
  apply Trial.Magnetic.private_channels hμ
  intro i hi x hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (mem_union_right _
    (Trial.Magnetic.mem_old.mpr ((mem_truth _ _).mpr
      (hb.union (Trial.Magnetic.inside_truth.mpr hq) i hi hx)))))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
