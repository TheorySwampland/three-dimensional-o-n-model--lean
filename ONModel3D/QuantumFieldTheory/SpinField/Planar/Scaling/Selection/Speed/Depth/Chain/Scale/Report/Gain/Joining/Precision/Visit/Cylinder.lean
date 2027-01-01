module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Exterior

/-! The empty exterior is the original cylinder functional at the same physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open MeasureTheory Critical Reference Network Network.Flow Finset
open Critical (Spacing)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (View encoded integrate)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply Block)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open scoped Classical
variable {κ A : Type} {F : Frame κ} {u d : ℝ} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    (hA : 1 ≤ F.protect) (hp : 0 < u) (hu : u < 1/2) (θ : Wide) (o : F.Tables)

def vacant : Block := ⟨0,Fin.elim0,Fin.elim0⟩

theorem vacant_compact : vacant.compact := fun i => Fin.elim0 i

theorem vacant_value (ω : Field 2) : vacant.value ω = 1 :=
  Finset.prod_of_isEmpty (ι := Fin 0) _

theorem vacant_integral (H : Mobius.Table → ℝ) : integrate vacant H = H 1 := by
  change (∫ x : QFTInfra.Foundation.Config 2 0,
    H (Mobius.Table.monic Fin.elim0 x) * ∏ i : Fin 0, (Fin.elim0 i : RealTest) (x i)) = _
  simp only [Mobius.Table.monic,Finset.prod_of_isEmpty,mul_one,integral_const]
  rw [Measure.real_def,volume_pi,Measure.pi_univ,Finset.univ_eq_empty,Finset.prod_empty,
    ENNReal.toReal_one,one_smul]

theorem cylinder_tested : Tested (Cylinder.read hA hu θ o (F.slice o θ.width)) :=
  ⟨_,fun _ => rfl⟩

theorem cylinder_respects (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width)) :
    Respects θ o hA hu (Cylinder.read hA hu θ o (F.slice o θ.width)) := by
  let W := Placement.empty
  have hw : Recovery.Exterior F u W := ⟨⟨(Placement.valid_empty F u).1,
    (Placement.valid_empty F u).2.1⟩,fun i => Fin.elim0 i⟩
  have he : ⇑(Cylinder.read hA hu θ o (F.slice o θ.width)) = ⇑(test θ o hA hu W) := by
    refine Tested.ext_point θ (cylinder_tested hA hu θ o) (tested θ o hA hu W) fun x => ?_
    rw [Cylinder.read_point,test,Slot.pairing_point,F.put_slice]
    refine hi Frame.unit _ _ ⟨x.property.1,x.property.2.1⟩ (hw.join hA x) ?_
    have hz : Mark.Tree.nodes W = ∅ := by
      ext y
      rw [Mark.Tree.mem_nodes]
      exact iff_of_false (fun ⟨i,_⟩ => Fin.elim0 i) (notMem_empty _)
    rw [Chart.Child.act_unit,image_id,Mark.Tree.nodes_join,hz,empty_union]
  intro x y h
  rw [he]
  exact h W hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
