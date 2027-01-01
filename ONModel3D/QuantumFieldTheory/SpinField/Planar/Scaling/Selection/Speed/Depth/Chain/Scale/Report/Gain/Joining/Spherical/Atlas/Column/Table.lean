module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Fiber

/-! A bounded measurable reading of a finite collection of local
diagrams supplies a continuous multilinear functional, normal in every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Experiment
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}


open Function
variable {I : Type} [Fintype I] (T : Table.Map (I → Local F u))

def reorder (x : Fin (Fintype.card I) → Local F u) := x ∘ Fintype.equivFin I

theorem measurable_reorder : Measurable (reorder (F := F) (u := u) (I := I)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fintype.equivFin I i)

def product : ContinuousMultilinearMap ℝ (fun _ : I => Mass F u) (N (I → Local F u)) :=
  (N.reindex reorder measurable_reorder).compContinuousMultilinearMap
    (ContinuousMultilinearMap.domDomCongr (Fintype.equivFin I).symm
      (N.tensor (Local F u) (Fintype.card I)))

def reader : ContinuousMultilinearMap ℝ (fun _ : I => Mass F u) ℝ :=
  ((N.eval _).flip T).compContinuousMultilinearMap product

theorem read_apply (x : I → Mass F u) :
    reader T x = N.eval _ (N.tuple (x ∘ (Fintype.equivFin I).symm))
      (N.pre reorder measurable_reorder T) :=
  N.eval_reindex ..

theorem tested [DecidableEq I] (Y : I → Mass F u) (i : I) :
    Tested (fun M => reader T (update Y i M)) := by
  let e := Fintype.equivFin I
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  obtain ⟨P,hP⟩ := tuple_tested (Y ∘ e.symm) j (N.pre reorder measurable_reorder T)
  refine ⟨P,fun M => ?_⟩
  dsimp only
  rw [read_apply,update_comp_eq_of_injective Y e.symm.injective]
  exact hP M

theorem product_atom (x : I → Local F u) :
    product (fun i => point η (x i)) =
      (∏ i, Slot.price F η.val (x i).val) • N.dirac x := by
  rw [show (fun i => point η (x i)) = (fun i => Slot.price F η.val (x i).val • N.dirac (x i))
    from rfl,product.map_smul_univ (fun i => Slot.price F η.val (x i).val)
      (fun i => N.dirac (x i))]
  refine congrArg (_ • ·) ?_
  let e := Fintype.equivFin I
  change N.reindex reorder measurable_reorder (N.tensor _ _ (fun i => N.dirac ((x ∘ e.symm) i))) = _
  rw [N.tensor_dirac,N.reindex_dirac]
  exact congrArg N.dirac (funext fun i => congrArg x (e.symm_apply_apply i))

theorem read_atom (x : I → Local F u) :
    reader T (fun i => point η (x i)) =
      (∏ i, Slot.price F η.val (x i).val) * T x := by
  change N.eval _ (product _) T = _
  rw [product_atom,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
