module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Given
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Bounded cylinder twist controls both walls and the free predictions

A single cylinder reading gives explicit costs at the corresponding
scale. Taking a uniform bound yields all three comparison statements.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open NonGaussian Filter

namespace WallGate

/-- A single cylinder at scale `r` suffices for the inner wall. -/
theorem cost_inner_at {r : ℕ} (hr : 2 ≤ r) :
    Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r))
      (Real.exp (2 * (6 * Current.standardCurvature r))) :=
  (Angle.uniformCross_wall (by omega : 1 ≤ 4 * r) (Angle.latticeCross_front hr)).cost
    (cube_disjoint (by omega))

theorem cost_inner (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_inner_of_boundedTwist ht
  exact ⟨Real.exp (2 * C), Real.exp_pos _, fun r hr => (h r hr).cost (cube_disjoint (by omega))⟩

private theorem annulus_disjoint {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    Disjoint (box m \ box (8 * r)) (cubeWall (4 * r + 1)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 ?_
  exact Critical.Cut.box_subset (by omega) (Finset.mem_sdiff.mp hy).1

theorem cost_outer_at {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    Cost betaChi (box m \ box (4 * r)) (box m \ box (8 * r)) (cubeWall (4 * r + 1))
      (Real.exp (2 * (125 * (6 * Current.standardCurvature r)))) := by
  have h := Angle.uniformCross_wall (by omega : 1 ≤ 4 * r) (Angle.latticeCross_front hr)
  exact (Angle.uniformCross_annulus (by omega) h _ _ fun _ hx =>
    (Finset.mem_sdiff.mp hx).2).cost (annulus_disjoint (by omega) m)

theorem cost_outer (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8 * r ≤ m →
      Cost betaChi (box m \ box (4 * r)) (box m \ box (8 * r)) (cubeWall (4 * r + 1)) C := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_outer_of_boundedTwist ht
  refine ⟨Real.exp (2 * C), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h] with r hr ha m hm
  exact (ha m hm).cost (annulus_disjoint hr m)

theorem exteriorPin (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ExteriorPin C := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_of_boundedTwist ht
  exact ⟨Real.exp (2 * C), Real.exp_pos _, exteriorPin_of_uniform h⟩

end WallGate

theorem predictionComparison (ht : Current.BoundedTwist) :
    PredictionComparison IsBoundedObservable := by
  obtain ⟨C, hC, h⟩ := WallGate.cost_inner ht
  exact PredictionComparison.of_cube hC (eventually_atTop.2 ⟨2, h⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
