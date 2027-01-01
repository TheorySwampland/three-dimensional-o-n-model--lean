module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Block
import Mathlib.Tactic.Ring

/-! Internal reversal acts on the polynomial of a marked graph
by changing the sign of each ordinary magnetic leg. This identity
persists after a translation in the radial chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Space encode token sign negative)
open Network.Mobius.Table (push push_X zoom)
open MvPolynomial

namespace Coordinate

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def reverse := push id (fun _ => (-1:ℝ))

theorem reverse_field (i : Fin 2 × Point 2) :
    reverse (MvPolynomial.X i) = -MvPolynomial.X i := by
  rw [reverse,push_X]
  simp

theorem reverse_word (Δ : ℝ) (z : Point 2) (x : Space ℝ) :
    reverse (zoom Δ z 1 (encode Δ x)) = zoom Δ z 1 (encode Δ (sign ℝ negative x)) := by
  let L := reverse.comp ((zoom Δ z 1).comp (encode Δ))
  let R := (zoom Δ z 1).comp ((encode Δ).comp (sign ℝ negative))
  have he (i) : L (token ℝ i) = R (token ℝ i) := by
    simp only [L,R,AlgHom.comp_apply,Mark.sign_token,map_smul,Mark.encode_token,fieldAt,
      zoom,push_X,one_smul,one_rpow,map_one,one_mul,reverse_field]
    change _ = (-1 : ℝ) • _
    rw [neg_one_smul,smul_neg]
    rfl
  change L x = R x
  induction x using AddMonoidAlgebra.induction_on with
  | of w =>
    change L (AddMonoidAlgebra.single w 1) = R (AddMonoidAlgebra.single w 1)
    induction w using Multiset.induction_on with
    | empty => exact (map_one L).trans (map_one R).symm
    | cons i w ih =>
      have hu : (AddMonoidAlgebra.single (i ::ₘ w) (1 : ℝ) : Space ℝ) =
          token ℝ i * AddMonoidAlgebra.single w 1 := by
        rw [token,Speed.Depth.Radial.Magnetic.Word.Cut.Free.token,
          AddMonoidAlgebra.single_mul_single,one_mul,Multiset.singleton_add]
      rw [hu,map_mul,map_mul,he,ih]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ hy => rw [map_smul,map_smul,hy]

open Letter.Packet.Field.Annulus.Symmetry (action halfTurn)
open Letter.Packet.Field.Annulus.Symmetry.Physical (half_state)
open Network.Mobius.Table (word Clean clean_induction state good_points state_word)
open Equator.Rigid (normalizedKernel)

theorem reverse_state {Q : FieldLaw 2} {Δ : ℝ} (s : Spectrum Q Δ)
    {t : Network.Mobius.Table} (ht : t ∈ Clean (Network.Mobius.Inner 0 1)) :
    action s.system s.orthogonal halfTurn (state (normalizedKernel Q) Δ t) =
      state (normalizedKernel Q) Δ (reverse t) := by
  refine clean_induction (p := fun x => action s.system s.orthogonal halfTurn
    (state (normalizedKernel Q) Δ x) = state (normalizedKernel Q) Δ (reverse x))
    ht ?_ (by simp) ?_ ?_
  · intro f hf hi
    have he : reverse (word f) = (-1:ℝ)^f.card • word f := by
      rw [Network.Mobius.Table.word,map_prod]
      have hr (i : Fin 2 × Point 2) : reverse (MvPolynomial.X i) =
          (-1:ℝ) • MvPolynomial.X i := by rw [reverse_field,neg_one_smul]
      simp only [hr,Finset.prod_smul,Finset.prod_const]
    rw [he,map_smul,state_word,half_state s.system s.orthogonal _ (good_points hf hi f.equivFin.symm)]
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  intro a t h
  rw [map_smul,map_smul,map_smul,map_smul,h]

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
