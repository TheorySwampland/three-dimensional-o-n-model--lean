module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Template
import Mathlib.Tactic.Abel

/-! The measured matrix is the actual marked ladder followed by the dual matrix at the starting sphere. The vacuum row has no extra step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (erase packet)
open Touch (through rear)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) [Fintype κ] (b : Book κ)
    (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (U : Sphere → Space J →ₗ[J] J) (g : Sphere) (X : Space J)

open Reconcile.Dynamic (state evaluates rule)
open Flow.Mark.Tree (nodes nodes_join)
open Flow.Joint.Density
open Flow.Room (Enclosure)

variable {F g} {w : Flow.Family}
    (hf : Fit F) (p : Flow.Slot.Placement F (1/3)) (he : F.ends = b.ends)


include hf p he

theorem inner_read (hg : ∃ z : ℤ, g.2.val = F.period^z) (i : κ)
    (j : Fin F.ends.count) (n : ℕ) :
    crest F b L G (resize F.ratio g) (Flow.Mark.word J ((F.ends.inner j).at F.ends.unit g)) n i =
      ∑ k, F.ends.left i k • L (state b L G F (rung F g k j n)) := by
  have h := Room.core_enclosure hf p hg j
  rw [← state_plain b L G hf h.proper.legal (Pattern.plain _ _ _),
    crowns b L G hf p he h,Annulus.crown]
  refine sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply,rung_state b L G hf p hg]

theorem bridge_read (hg : ∃ z : ℤ, g.2.val = F.period^z) (i j : κ) (n : ℕ) :
    bridge F b L G g n i j =
      ∑ d : Fin F.ends.count × Fin F.ends.count, (F.ends.left i d.1 * F.ends.right j d.2) •
        L (state b L G F (rung F g d.1 d.2 n)) := by
  rw [bridge,Matrix.of_apply,Wall.front he,Fintype.sum_prod_type_right]
  let R := (rear b L (sphere F.ratio (resize F.ratio g) n) i).comp
    (through F b L G (resize F.ratio g) n)
  change R _ = _
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,← Algebra.smul_def]
  have hm := inner_read b L G hf p he hg i k n
  change R _ = _ at hm
  rw [hm,Finset.smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm (F.ends.left i l),mul_smul]

theorem feedback_unit (n : ℕ) :
    feedback F b L G Frame.unit n =
      bridgeMatrix F (L ∘ state b L G F) (n+1) * G Frame.unit := by
  unfold feedback
  refine congrArg (· * G Frame.unit) (Matrix.ext fun i j => ?_)
  rw [bridge_read b L G hf p he (g := Frame.unit) ⟨0,(zpow_zero _).symm⟩,bridgeMatrix,
    Matrix.of_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
