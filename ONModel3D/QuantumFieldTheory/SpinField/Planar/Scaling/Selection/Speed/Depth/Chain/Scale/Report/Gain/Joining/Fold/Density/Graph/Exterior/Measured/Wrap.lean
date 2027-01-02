module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
import Mathlib.Tactic.Abel

/-! Identify every marked and empty shell with its actual dynamic state. The old diagram may itself contain chains. -/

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


include hf

theorem state_plain (hw : Legal F.protect F.ratio.val w.2) (hc : Plain w) :
    state b L G F w = Flow.Mark.word J w :=
  (evaluates b L G hf hw).unique
    (Flow.Mark.Tree.evaluates_plain hf.one F.ratio_ge hc hw
      (fun i => by rw [rule,mul_one])) hf.one F.ratio_ge

theorem state_one : state b L G F vacant = (1 : Space J) := by
  rw [state_plain b L G hf (Annulus.vacant_proper F).legal Annulus.vacant_plain]
  exact Finset.prod_of_isEmpty (ι := Fin 0) _

theorem wrapped (e : Enclosure F w g) (n : ℕ) :
    masked F b L G U g (state b L G F w) n =
      U (sphere F.ratio g n) (state b L G F (Frame.wrap ((w,g),n))) := by
  rw [masked,Touch.through_apply,Frame.wrap]
  exact congrArg _ (Touch.wrap b L G hf e n).symm

theorem shells (hg : ∃ p : ℤ, g.2.val = F.period^p) (w : Flow.Family) (n : ℕ) :
    masked F b L G U g 1 n =
      U (sphere F.ratio g n) (state b L G F (Frame.shellsOnly ((w,g),n))) := by
  rw [← state_one b L G hf,wrapped b L G U hf (Annulus.vacant_enclosure hg),Frame.wrap]
  dsimp only
  rw [Annulus.vacant_join]
  rfl

include p in
theorem core (hg : ∃ p : ℤ, g.2.val = F.period^p) (i : Fin F.ends.count) (n : ℕ) :
    masked F b L G U (resize F.ratio g) (Flow.Mark.word J ((F.ends.inner i).at F.ends.unit g)) n =
      U (sphere F.ratio g (n+1)) (state b L G F (F.core' i (g,n))) := by
  have e := Room.core_enclosure hf p hg i
  rw [← state_plain b L G hf e.proper.legal (Pattern.plain _ _ _),
    wrapped b L G U hf e,shift]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
