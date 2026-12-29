module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Torus.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Ring
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open StatisticalMechanics.Cylinder
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open scoped InnerProductSpace

private theorem torus_reindex {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (e : A ≃+ B) (p : Site →+ A) :
    torusPartition 2 betaChi p = torusPartition 2 betaChi (e.toAddMonoidHom.comp p) := by
  unfold torusPartition
  rw [← integral_spinProduct_reindex e.toEquiv (torusWeight betaChi p)]
  apply integral_congr_ae
  filter_upwards with z
  unfold torusWeight torusEnergy
  apply congrArg (fun v : ℝ => Real.exp (betaChi * v))
  change (∑ x : A, ∑ i : Fin 3, ⟪(z (e x)).val,(z (e (x + p (Pi.single i 1)))).val⟫_ℝ) =
    ∑ y : B, ∑ i : Fin 3, ⟪(z y).val,(z (y + e (p (Pi.single i 1)))).val⟫_ℝ
  simp only [map_add]
  exact Equiv.sum_comp e.toEquiv
    (fun y => ∑ i : Fin 3, ⟪(z y).val,(z (y + e (p (Pi.single i 1)))).val⟫_ℝ)

private def cubePrism (S : Threshold.Side) :
    Threshold.Cube S ≃+ ZMod S.val × ZMod S.val × ZMod S.val where
  toFun z := (z 0,z 1,z 2)
  invFun z := ![z.1,z.2.1,z.2.2]
  left_inv z := by
    funext i
    fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨x,y,z⟩
    rfl
  map_add' _ _ := rfl

/-- The full XY partition function on a cubic torus equals the spectral
partition function of the periodic cylinder with the same side lengths. -/
theorem partition_spectral (L : ℕ+) (hL : Even L.val) (h4 : 4 ≤ L.val) :
    partition (Threshold.project ⟨L.val,hL,h4⟩) Finset.univ =
      Spectral.partition 2 L betaChi L.val := by
  let S : Threshold.Side := ⟨L.val,hL,h4⟩
  let _ : NeZero L.val := Threshold.sideNeZero S
  have h := torus_reindex (cubePrism S) (Threshold.project S)
  change torusPartition 2 betaChi (Threshold.project S) =
    torusPartition 2 betaChi (FixedCenter.Large.prismMap L.val L.val) at h
  rw [partition_full]
  exact h.trans (Cylinder.Periodic.partition 2 L betaChi_pos.le ((by decide : 2 ≤ 4).trans h4)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
