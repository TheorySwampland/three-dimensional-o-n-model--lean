module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Gram

/-! The simultaneous action on the radial Hilbert space
commutes with each positive contraction. The two distinguished
subactions recover the existing cube action and word parity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Stress.Insertion.Radial
open Uniqueness.Rank.Radial
open Recovery.Letter.Restart.Symmetry (matrix point matrix_point)


variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))

def action : Group3 →* (space Q Δ ≃ₗᵢ[ℝ] space Q Δ) where
  toFun g := {
    toFun := linear Q Δ g
    invFun := linear Q Δ g⁻¹
    left_inv v := by rw [← linear_mul s ho,inv_mul_cancel,linear_one s ho]
    right_inv v := by rw [← linear_mul s ho,mul_inv_cancel,linear_one s ho]
    map_add' := map_add _
    map_smul' := map_smul _
    norm_map' := linear_norm s ho g }
  map_one' := LinearIsometryEquiv.ext (linear_one s ho)
  map_mul' g h := LinearIsometryEquiv.ext (linear_mul s ho g h)

theorem action_vector (g : Group3) (a : Word) :
    action s ho g (vector (magneticExtension (normalizedKernel Q)) Δ a) =
      factor g.2 a.label • vector (magneticExtension (normalizedKernel Q)) Δ (moved g a) :=
  linear_vector s ho g a

theorem action_state (g : Group3) {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Good x) :
    action s ho g (state (magneticExtension (normalizedKernel Q)) Δ l x) =
      factor g.2 l • state (magneticExtension (normalizedKernel Q)) Δ
        (g.2.perm ∘ l) ((matrix g.1).mulVec ∘ x) := by
  rw [← matrix_cube,state,dite_eq_left hx,state,dite_eq_left
    (hx.spatial (Cube.orthogonal (cube g.1)))]
  exact action_vector s ho g (hx.word l)

theorem action_spatial (u : Axis) (v : space Q Δ) :
    action s ho (u,1) v = Cube.representation s.geometry.conformal (cube u) v := by
  have he : linear Q Δ (u,1) = spatial (magneticExtension (normalizedKernel Q)) Δ
      (Cube.matrix (cube u)) := by
    apply clm_ext_vector
    intro a
    rw [linear_vector s ho,signed,Cube.spatial_word s.geometry.conformal]
    change factor 1 a.label • _ = _
    rw [factor_one,one_smul]
    rfl
  exact DFunLike.congr_fun he v

def halfTurn : Group3 := (1,⟨1,fun _ => true⟩)

theorem action_half (a : Word) :
    action s ho halfTurn (vector (magneticExtension (normalizedKernel Q)) Δ a) =
      (-1:ℝ)^a.length • vector (magneticExtension (normalizedKernel Q)) Δ a := by
  have he : moved halfTurn a = a := by
    rw [moved,show halfTurn.1 = 1 from rfl,map_one,Cube.word_one]
    rfl
  rw [action_vector,he]
  refine congrArg (· • vector (magneticExtension (normalizedKernel Q)) Δ a) ?_
  change (∏ _ : Fin a.length, (-1:ℝ)) = _
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem action_flow {t : ℝ} (ht : UnitRadius t) (g : Group3) (v : space Q Δ) :
    action s ho g (flow (magneticExtension (normalizedKernel Q)) Δ t v) =
      flow (magneticExtension (normalizedKernel Q)) Δ t (action s ho g v) := by
  let K := magneticExtension (normalizedKernel Q)
  have hf (a : Word) : flow K Δ t (vector K Δ a) =
      energy Δ a.length t • vector K Δ (ht.word a) := by
    rw [← lift_raw _ _ a,flow_lift s.geometry.conformal s.geometry.bounded ht,
      ← lift_shrink _ _ ht,shrink_raw,map_smul,lift_raw]
  have he : (linear Q Δ g).comp (flow K Δ t) = (flow K Δ t).comp (linear Q Δ g) := by
    apply clm_ext_vector
    intro a
    change action s ho g (flow K Δ t (vector K Δ a)) =
      flow K Δ t (action s ho g (vector K Δ a))
    rw [hf,map_smul,action_vector,action_vector,map_smul,hf,moved_shrink,smul_comm]
    rfl
  exact DFunLike.congr_fun he v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
