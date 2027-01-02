module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Crown
import Mathlib.Tactic.Abel

/-! Recover the free template row, its marked core and the vacuum column using the endpoint lists of the original diagram. -/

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


include he in
theorem shell_read (g : Sphere) (n : ℕ) (i : κ) :
    shell F b U g n i = ∑ k, F.ends.right i k •
      U (sphere F.ratio g (n+1)) (Flow.Mark.word J ((F.ends.inner k).at F.ends.unit g)) := by
  rw [shell,Wall.front he,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,Algebra.smul_def]

include hf he p

theorem tail_read (hg : ∃ n : ℤ, g.2.val = F.period^n) (T : ℕ) (i : κ) :
    tail F b L G U g T i = ∑ j ∈ range T, ∑ k, F.ends.right i k •
      U (sphere F.ratio g (j+1)) (state b L G F (F.core' k (g,j))) := by
  refine sum_congr rfl fun j _ => ?_
  rw [masked,Wall.front he,map_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,Algebra.smul_def,← core b L G U hf p hg]
  rfl

theorem hollow_read (hg : ∃ p : ℤ, g.2.val = F.period^p) (i : κ) (n : ℕ) (u : Fin 1) :
    hollow F b L G g n i u =
      ∑ k, F.ends.left i k • L (state b L G F (F.crown k ((vacant,g),n))) :=
  vacuum b L G hf p he hg i n

theorem swing_read (e : Enclosure F w g) (i : κ) (n : ℕ) :
    swing F b L G g (state b L G F w) (L (state b L G F w)) n i =
      ∑ k, F.ends.left i k •
        (L (state b L G F (join w (F.crown k ((w,g),n)))) -
          L (state b L G F w) * L (state b L G F (F.crown k ((w,g),n)))) := by
  rw [swing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,crowns b L G hf p he e,
    vacuum b L G hf p he e.power]
  simp only [Annulus.crown,Function.comp_apply,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_sub,mul_smul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
