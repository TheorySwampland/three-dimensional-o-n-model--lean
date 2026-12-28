module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import UniqueCFT.Field.TwoPointGeometry

/-! The two-point kernel in the moving box unit is even by
translation invariance at each temperature. Thus its invariance
under rotations also gives equality at equal Euclidean radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat OrderedPhase OrderedPhase.Rotation
open scoped Topology

variable {P : FieldLaw 2} {D : ℝ}

theorem InWindow.kernel_neg (h : InWindow D P) (X : Point 2) :
    Reheat.kernel P (-X) = Reheat.kernel P X := by
  by_cases hx : X = 0
  · simp [hx]
  obtain ⟨b, u, hu, _, hl⟩ := h
  let x (i : ℕ) := index (scale (u i)) X
  have ht : Tendsto (fun i => Stress.position (mesh (u i)) (x i)) atTop (𝓝 X) :=
    (tendsto_snap (grows hu) X).congr fun i => (snap_position (u i) X).symm
  have hn : Tendsto (fun i => Stress.position (mesh (u i)) (-x i)) atTop (𝓝 (-X)) := by
    refine ht.neg.congr fun i => ?_
    funext j
    simp [Stress.position]
  refine tendsto_nhds_unique_of_eventuallyEq
    (point_limit hu hl (neg_ne_zero.mpr hx) (x := fun i => -x i) hn)
    (point_limit hu hl hx ht) (Eventually.of_forall fun i => ?_)
  exact congrArg (_ * ·) (spinTwoPoint_neg (input (b i)).reflected.stationary (x i))

theorem InWindow.kernel_orthogonal (h : InWindow D P) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (ho : Q.transpose * Q = 1) (X : Point 2) :
    Reheat.kernel P (Q.mulVec X) = Reheat.kernel P X := by
  have hd : Q.det ^ 2 = 1 := by
    simpa only [sq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det ho
  rcases sq_eq_one_iff.mp hd with hQ | hQ
  · exact h.kernel_rotation Q ho hQ X
  have hn := h.kernel_rotation (-Q) (by simp [ho]) (by norm_num [Matrix.det_neg, hQ]) X
  rwa [Matrix.neg_mulVec, h.kernel_neg] at hn

theorem InWindow.kernel_eq (h : InWindow D P) {X Y : Point 2}
    (he : Critical.Interaction.radius X = Critical.Interaction.radius Y) :
    Reheat.kernel P X = Reheat.kernel P Y := by
  rw [Stress.Geometry.interaction_radius, Stress.Geometry.interaction_radius] at he
  obtain ⟨Q, hQ, hr⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq X Y
    (by rw [← Stress.Geometry.radius_sq, ← Stress.Geometry.radius_sq, he])
  rw [← hr, h.kernel_orthogonal hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
