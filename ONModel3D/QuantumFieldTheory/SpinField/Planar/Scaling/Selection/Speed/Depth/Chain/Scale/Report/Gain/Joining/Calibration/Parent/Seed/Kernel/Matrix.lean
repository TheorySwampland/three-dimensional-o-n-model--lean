module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Contract

/-! Sum the two endpoint polynomials against the moving inverse Gram matrix and retain the signed action for every pair of node tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Finset Network Network.Flow
open Mark (Space word fill)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Experiment.Price (action_plain plain_turn)
open Turn.Column (readNodes read_word)
open Mark.Group (action)
open scoped Classical

variable {κ : Type} {F : Frame κ}

open Network.Eliminate (low bandTurn)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Mark.Group.Band (Covariant)
open Experiment.Price (rotate)
open Coordinate (chart)
open Critical
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {x y : κ → Space ℝ} {D : Slot.Block κ}

def matrix (F : Frame κ) (D : Slot.Block κ) (i : Fin F.ends.count × Fin F.ends.count) : ℝ :=
  ∑ k, (∑ j, D (Pi.single k 1) j * F.ends.right j i.2) * F.ends.left k i.1

def rear (F : Frame κ) (i : κ) : Space ℝ :=
  ∑ j, F.ends.left i j • word ℝ (F.topWord j Frame.unit.2)

theorem rear_eq {b : Mark.Book κ} (he : F.ends = b.ends) :
    rear F = b.rear ℝ Frame.unit := by
  funext i
  rw [rear,Mark.Book.rear_eq]
  unfold Frame.topWord
  rw [he]
  rfl

theorem fold_pair (F : Frame κ) (D : Slot.Block κ) (B : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ) :
    (∑ i, B (rear F i) (applied (Mark.column F ℝ) D i)) =
      ∑ j, matrix F D j * B (word ℝ (F.topWord j.1 Frame.unit.2))
        (word ℝ (F.lowWord j.2)) := by
  have ha (k : κ) :
      B (rear F k) (applied (Mark.column F ℝ) D k) =
        ∑ i, ∑ n, ∑ j, D (Pi.single k 1) n * (F.ends.right n j *
          (F.ends.left k i * B (word ℝ (F.topWord i Frame.unit.2))
            (word ℝ (F.lowWord j)))) := by
    rw [rear,map_sum,LinearMap.sum_apply]
    simp only [applied,Mark.fill_apply,Mark.column,map_sum,map_smul,LinearMap.smul_apply,
      Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul,mul_sum]
  simp only [ha,matrix,Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun n _ => by ring

def turn (g : Group3) (B : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ) :
    Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ :=
  LinearMap.compl₂ (B.comp (action ℝ g).toLinearMap) (action ℝ g).toLinearMap

theorem uniform_matrix (hf : Covariant sp e (Mark.column F ℝ))
    (hr : Covariant sp e (rear F)) (hD : ∀ g, Commute (rotate sp e g) D) :
    PairInvariant F (matrix F D) := by
  intro g V
  have h := contract hr (covariant hf hD) g (pair V)
  change (∑ i, turn g (pair V) (rear F i) (applied (Mark.column F ℝ) D i)) = _ at h
  rw [fold_pair,fold_pair] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact sum_congr rfl fun j _ => congrArg (_ * ·)
      (pair_action g V (F.topWord_plain j.1 Frame.unit.2) (F.lowWord_plain j.2)).symm
  exact sum_congr rfl fun j _ => congrArg (_ * ·)
    (pair_word V (F.topWord_plain j.1 Frame.unit.2) (F.lowWord_plain j.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
