module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Covariance

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-! # Cubic rotations inside the common Haar frame -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix
open scoped InnerProductSpace

theorem turn_mul (g h : SpinGroup 3) (x : Point 2) :
    turn (g * h) x = turn g (turn h x) := rfl

theorem turn_add (g : SpinGroup 3) (x y : Point 2) : turn g (x + y) = turn g x + turn g y :=
  congrArg WithLp.ofLp (map_add g.val (WithLp.toLp 2 x) (WithLp.toLp 2 y))

namespace Cube

variable (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)

theorem exists_frame (Q : Tensor) (hQ : Qᵀ * Q = 1) :
    ∃ g : SpinGroup 3, ∀ x : Point 2, turn g x = Q *ᵥ x := by
  have hi (x y : EuclideanSpace ℝ (Fin 3)) :
      ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    apply PiLp.ext
    intro i
    change (Qᵀ.mulVec (Q.mulVec y.ofLp)) i = y.ofLp i
    rw [mulVec_mulVec, hQ, one_mulVec]
  let L : SpinSpace 3 ≃ₗᵢ[ℝ] SpinSpace 3 :=
    (Q.toEuclideanLin.isometryOfInner hi).toLinearIsometryEquiv rfl
  refine ⟨Unitary.linearIsometryEquiv.symm L, fun x => ?_⟩
  change (Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm L)
    (WithLp.toLp 2 x)).ofLp = _
  rw [MulEquiv.apply_symm_apply]
  rfl

def frame : SpinGroup 3 :=
  (exists_frame (cubeMatrix π s) (Chain.cube_ortho π s)).choose

theorem frame_apply (x : Point 2) : turn (frame π s) x = cubeMatrix π s *ᵥ x :=
  (exists_frame (cubeMatrix π s) (Chain.cube_ortho π s)).choose_spec _

theorem coord (x : Point 2) (i : Fin 3) :
    turn (frame π s) x i = (direction (s i) : ℝ) * x (π i) := by
  simp [frame_apply, cubeMatrix, Matrix.mulVec, dotProduct, ite_mul]

theorem frame_embed (x : Site) :
    turn (frame π s) (embed x) = embed (signedPermutation π (direction ∘ s) x) := by
  funext i
  rw [coord]
  simp only [embed, signedPermutation, Function.comp_apply, Int.cast_mul]

theorem stable : turn (frame π s) ⁻¹' Response.Cell.cube = Response.Cell.cube := by
  have h (x : Point 2) (i : Fin 3) : ‖turn (frame π s) x i‖ = ‖x (π i)‖ := by
    rw [coord]
    cases s i <;> simp [direction]
  ext x
  simp only [Set.mem_preimage, Response.Cell.cube, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2), h]
  constructor
  · intro he i
    simpa only [π.apply_symm_apply] using he (π.symm i)
  · exact fun he i => he (π i)

theorem direction_unit (i : Fin 3) :
    (direction ∘ s) i = 1 ∨ (direction ∘ s) i = -1 := by
  cases h : s i <;> simp [h, direction]

def sites : Site ≃ Site :=
  Equiv.ofBijective (signedPermutation π (direction ∘ s))
    (OrderedPhase.Wall.signedPermutation_bijective π _ (direction_unit s))

def spin : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 where
  toFun σ := σ ∘ sites π s
  invFun σ := σ ∘ (sites π s).symm
  left_inv σ := by simp [Function.comp_assoc]
  right_inv σ := by simp [Function.comp_assoc]
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

theorem spin_preserving {ν : Law} (hν : IsFreeBoundaryState betaChi ν) :
    MeasurePreserving (spin π s) ν.toMeasure ν.toMeasure :=
  (Threshold.reflected hν).1.cubic π _ (direction_unit s)

def point : Point 2 ≃ᵐ Point 2 where
  toFun := turn (frame π s)
  invFun := turn (frame π s)⁻¹
  left_inv x := turn_inv _ x
  right_inv x := by simpa only [inv_inv] using turn_inv (frame π s)⁻¹ x
  measurable_toFun := (Root.Frame.turn_preserving _).measurable
  measurable_invFun := (Root.Frame.turn_preserving _).measurable

theorem point_preserving :
    MeasurePreserving (point π s) (volume.restrict Response.Cell.cube)
      (volume.restrict Response.Cell.cube) := by
  have he := (Root.Frame.turn_preserving (frame π s)).restrict_preimage
    Response.Cell.compact_cube.measurableSet
  rw [stable] at he
  exact he

end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
