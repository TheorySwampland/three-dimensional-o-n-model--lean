module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Gram

/-! The signed permutations act isometrically on the magnetic space and commute with radial evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)

open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Permutation

open Symmetry (linear signed)

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial
open Recovery.Letter.Restart.Symmetry (matrix matrix_point)
open Letter.Packet.Field.Annulus.Symmetry (moved moved_one moved_mul moved_label
  moved_shrink cube matrix_cube recolor factor_append factor_mul factor_one Axis)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)

variable (s : Data Q K Δ) (ho : SignedLaw Q)

def action : Group3 →* (Hall K Δ ≃ₗᵢ[ℝ] Hall K Δ) where
  toFun g := {
    toFun := linear K Δ g
    invFun := linear K Δ g⁻¹
    left_inv v := by rw [← linear_mul s ho,inv_mul_cancel,linear_one s ho]
    right_inv v := by rw [← linear_mul s ho,mul_inv_cancel,linear_one s ho]
    map_add' := map_add _
    map_smul' := map_smul _
    norm_map' := linear_norm s ho g }
  map_one' := LinearIsometryEquiv.ext (linear_one s ho)
  map_mul' g h := LinearIsometryEquiv.ext (linear_mul s ho g h)

theorem action_vector (g : Group3) (a : Word) :
    action s ho g (vector (magneticExtension K) Δ a) =
      factor g.2 a.label • vector (magneticExtension K) Δ (moved g a) :=
  linear_vector s ho g a

theorem action_state (g : Group3) {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Good x) :
    action s ho g (state (magneticExtension K) Δ l x) =
      factor g.2 l • state (magneticExtension K) Δ
        (g.2.perm ∘ l) ((matrix g.1).mulVec ∘ x) := by
  rw [← matrix_cube,state,dite_eq_left hx,state,dite_eq_left
    (hx.spatial (Cube.orthogonal (cube g.1)))]
  exact action_vector s ho g (hx.word l)

theorem action_flow {t : ℝ} (ht : UnitRadius t) (g : Group3) (v : Hall K Δ) :
    action s ho g (flow (magneticExtension K) Δ t v) =
      flow (magneticExtension K) Δ t (action s ho g v) := by
  let V := magneticExtension K
  have hf (a : Word) : flow V Δ t (vector V Δ a) =
      energy Δ a.length t • vector V Δ (ht.word a) := by
    rw [← lift_raw _ _ a,flow_lift s.conformal s.bounded ht,
      ← lift_shrink _ _ ht,shrink_raw,map_smul,lift_raw]
  have he : (linear K Δ g).comp (flow V Δ t) = (flow V Δ t).comp (linear K Δ g) := by
    apply clm_ext_vector
    intro a
    change action s ho g (flow V Δ t (vector V Δ a)) =
      flow V Δ t (action s ho g (vector V Δ a))
    rw [hf,map_smul,action_vector,action_vector,map_smul,hf,moved_shrink,smul_comm]
    rfl
  exact DFunLike.congr_fun he v

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
