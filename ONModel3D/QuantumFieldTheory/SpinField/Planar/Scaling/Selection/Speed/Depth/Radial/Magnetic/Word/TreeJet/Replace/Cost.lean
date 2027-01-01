module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Forward

/-! Compare a bounded test on a displaced cube with the law of its own free cube, with no regularity assumption on the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}


open WallGate
open StatisticalMechanics (volumeLaw)

def Cost (C : ℝ) :=
  ∀ {r n : ℕ} {x : Site} {X : Observable}, 0 < r → 2*r ≤ n → x ∈ box n →
    IsBoundedObservable X → DependsOn X (box r : Set Site) →
    (∫ σ, |relocate x X σ| ∂(freeCube n).toMeasure) ≤
      C * ∫ σ, |X σ| ∂(freeCube r).toMeasure

theorem cost : ∃ C > (0:ℝ), Cost C := by
  obtain ⟨C,hC,h⟩ := heatedPinning Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro r n x X hr hn hx hX hs
  let D := StatisticalMechanics.move x (box (4*r))
  have hd : D ⊆ box (4*n) := Displacement.Posterior.inside hx hn
  have H : WallGate.Family (box (4*n)) (fun _ : Unit => D)
      (fun _ => StatisticalMechanics.move x (box r))
      (fun _ => StatisticalMechanics.move x (cubeWall (4*r))) :=
    ⟨fun _ => hd,fun _ _ h => (h (Subsingleton.elim _ _)).elim,
      fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have hc := (h betaChi Threshold.betaChi_pos.le le_rfl r hr).1
  have hm := H.bounded_estimate Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
    (C := fun _ => C) (F := fun _ => relocate x X) (fun _ => hC) (fun _ => hc.move_by x)
    (fun _ => hX.translate x) (fun _ => shift_dependsOn hs x)
  simp only [Fintype.prod_unique] at hm
  exact hm.trans_eq (congrArg (C * ·) (WallGate.shifted_integral hX.1.abs x (box (4*r))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
