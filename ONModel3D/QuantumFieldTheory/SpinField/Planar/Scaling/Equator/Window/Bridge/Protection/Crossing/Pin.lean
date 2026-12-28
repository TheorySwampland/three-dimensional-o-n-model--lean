module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono

/-! Uniform crossing at any smaller radii of the critical XY spins. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing

open NonGaussian NonGaussian.Bridge Threshold
open Stress.Fixed.Gap.Arm.Tail
open Stress.Fixed.Construction.WallGate Stress.Fixed.Construction.WallGate.Angle

/-- Decreasing any collection of radii can only improve the upper
bound given by the unweakened wired cross moment. -/
theorem of_uniform {Λ S T : Finset Site} (hd : Disjoint S T) {C : ℝ}
    (hc : UniformCross Λ S T C) {q : ↥Λ → ℝ} (hq : q ≤ 1) :
    let g := freeGraph betaChi_pos.le Λ
    FK.total g.left g.right (g.weaken q) (Colour.Across g (fun x => x.val ∈ S)
        (fun x => x.val ∈ T)) ≤
      2 * C * FK.total g.left g.right (g.weaken q) (fun _ => True) := by
  let g := freeGraph betaChi_pos.le Λ
  let A := region Λ S
  let B := region Λ T
  have hAB : Disjoint A B := region_disjoint hd
  have hJ : g.weaken q ≤ g.coupling :=
    (show g.weaken q ≤ g.weaken 1 from fun e => g.weaken_mono hq e).trans_eq g.weaken_one
  suffices h : FK.total g.left g.right (g.weaken q) (Colour.Across g (· ∈ A) (· ∈ B)) ≤
      2 * C * FK.total g.left g.right (g.weaken q) (fun _ => True) by
    simpa only [A, B, mem_region] using h
  refine across_le g (g.weaken_nonneg q) hAB ?_
  intro t ht
  refine le_trans (cross_mono _ _ (g.weaken_nonneg q) hJ
    (show 0 ≤ pinField A t from fun _ => ite_nonneg ht.le le_rfl)
    (show 0 ≤ pinField B t from fun _ => ite_nonneg ht.le le_rfl) le_rfl le_rfl ?_) ?_
  · intro i
    by_cases hi : i ∈ A
    · rw [pinField, pinField, ite_eq_right (Finset.disjoint_left.mp hAB hi), mul_zero]
    · rw [pinField, ite_eq_right hi, zero_mul]
  · unfold A B
    rw [pinField_region, pinField_region]
    exact hc t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing
end
