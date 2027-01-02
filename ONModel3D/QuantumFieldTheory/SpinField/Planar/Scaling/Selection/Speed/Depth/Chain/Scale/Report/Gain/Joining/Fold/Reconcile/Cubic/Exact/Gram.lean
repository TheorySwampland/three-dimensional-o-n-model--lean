module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Contract

/-! The two ends of a wall use the same signed report functional. Their
Gram matrix and formal inverse therefore have the same orthogonal conjugation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Network Diagram WordJet PowerSeries Finset
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open Cut.Free (functional)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ]

theorem basis_matrix {J E : Type} [CommRing J] [CommRing E] [Algebra J E]
    (L : E →ₗ[J] J) (T : Matrix κ κ J) (A B : κ → E) (k l : κ) :
    L ((∑ i, T i k • A i) * (∑ j, T j l • B j)) =
      (Tᵀ * Matrix.of (fun i j => L (A i * B j)) * T) k l := by
  rw [mul_sum,map_sum,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,map_sum,Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,Matrix.transpose_apply,
    Matrix.of_apply,smul_eq_mul,smul_eq_mul]
  ac_rfl

variable [DecidableEq κ] {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    {b : Book κ} {T : Matrix κ κ ℝ}
    (h : Rotation b a T) (p : Motion a x y) (g : ReadingAt s')

namespace Rotation
include h

theorem matrix (i : Chain s) (j : ℕ) :
    ((b.scheme s).wall i j).matrix C (pull p g) =
      (T.map C)ᵀ * ((b.scheme s').wall (p.ring i) j).matrix C g * T.map C := by
  refine Matrix.ext fun k l => ?_
  rw [gram,pair,map_mul,h.rear_value p _ g,h.front_value p _ g,basis_matrix]
  have he : Matrix.of (fun u v =>
      functional g (value b g (((b.scheme s').wall (p.ring i) j).outside u) *
        value b g (((b.scheme s').wall (p.ring i) j).inside v))) =
      ((b.scheme s').wall (p.ring i) j).matrix C g := by
    refine Matrix.ext fun u v => ?_
    exact (gram b g (p.ring i) j u v).symm
  rw [he]

theorem inverse (i : Chain s) (j : ℕ) :
    Arm.inverse (((b.scheme s).wall i j).matrix C (pull p g)) =
      (T.map C)ᵀ * Arm.inverse (((b.scheme s').wall (p.ring i) j).matrix C g) * T.map C := by
  rw [h.matrix p g,conjugate_inverse h.valid]

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
