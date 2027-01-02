module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Wrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weight
import Mathlib.Tactic.Abel

/-! A direct observation of the exterior template equals the dynamic packet paired against the outer template. The crest is evaluated on shell number n. -/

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


include hf p

theorem crown (e : Enclosure F w g) (i : Fin F.ends.count) (n : ℕ) :
    L (state b L G F (join w (F.crown i ((w,g),n)))) =
      L (Flow.Mark.word J ((F.ends.outer i).at F.ends.unit (sphere F.ratio g n)) *
        through F b L G g n (state b L G F w)) := by
  have hu : sphere F.ratio g n = Room.top F.ratio g n :=
    Prod.ext rfl (Subtype.ext (Room.top_val _ _ _).symm)
  have ht := Room.clear_outer hf p (Room.power_top e.power n) i
  have hn : nodes (join w (F.crown i ((w,g),n))) =
      nodes ((F.ends.outer i).at F.ends.unit (Room.top F.ratio g n)) ∪
        nodes (join w (ring g n)) := by
    change nodes (join w (reachOut F.ratio F.ends.unit (F.ends.outer i)
      (Room.bottom F.ratio g 1) n)) = _
    rw [Room.crown_eq,nodes_join,nodes_join,nodes_join w (ring _ _)]
    ac_rfl
  rw [Touch.opened b L G hf ht (e.local_at hf n) (e.wrap n) (e.crown hf p i n) hn,
    Touch.reader_plain b L G hf ht (Pattern.plain _ _ _),Touch.wrap b L G hf e,
    Touch.through_apply,hu]

include he

theorem crowns (e : Enclosure F w g) (i : κ) (n : ℕ) :
    crest F b L G g (state b L G F w) n i =
      Annulus.crown F (L ∘ state b L G F) (w,g) n i := by
  rw [crest,rear,LinearMap.comp_apply,LinearMap.mul_apply',Wall.rear he,
    sum_mul,map_sum,Annulus.crown]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc,map_smul,smul_eq_mul,Function.comp_apply,
    crown b L G hf p e,Algebra.smul_def]

theorem vacuum (hg : ∃ p : ℤ, g.2.val = F.period^p) (i : κ) (n : ℕ) :
    crest F b L G g 1 n i =
      ∑ k, F.ends.left i k • L (state b L G F (F.crown k ((vacant,g),n))) := by
  rw [← state_one b L G hf,crowns b L G hf p he (Annulus.vacant_enclosure hg)]
  simp only [Annulus.crown,Function.comp_apply,Annulus.vacant_join]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
