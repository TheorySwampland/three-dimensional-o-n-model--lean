module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Initial

/-! A coefficient calculated in the fine physical collar
also gives a coefficient in the larger measurement chart,
with exactly the same point mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

def extend (F : Frame κ) (r : ℝ) (hv : v ≤ u) (X : Finset Site) :=
  Start.includeCell F r hv (Finset.Subset.refl X)

theorem extend_norm (hv : v ≤ u) : ‖extend F r hv X‖ ≤ 1 :=
  Start.includeCell_bound _ _

theorem extend_twice {w : ℝ} (hv : v ≤ u) (hw : w ≤ v) (x : Space F w r X) :
    extend F r hv X (extend F r hw X x) = extend F r (hw.trans hv) X x := by
  apply N.ext
  intro f
  simp only [extend,Start.includeCell,N.eval_reindex]
  exact congrArg (N.eval _ x) (Network.Table.ext fun _ => by
    simp only [N.pre_apply])

def larger (hv : v ≤ u) {J : G →L[ℝ] Space F v r X}
    (s : Start.Shell F v r X G J K) :
    Start.Shell F u r X G ((extend F r hv X).comp J) K where
  series n := (extend F r hv X).compContinuousMultilinearMap (s.series n)
  order n hn := by
    rw [s.order n hn]
    exact ContinuousMultilinearMap.ext fun _ => map_zero (extend F r hv X)
  zero := by
    rw [s.zero]
    exact ContinuousMultilinearMap.ext fun _ => map_zero (extend F r hv X)
  first y := congrArg (extend F r hv X) (s.first y)
  bound n := (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (extend_norm hv)).trans (s.bound n))

theorem read_local (hv : v ≤ u) (S : Start.Source F v r θ G) (hη : η.val ≤ θ.val)
    (x : Site) (y : G) :
    home x (extend F r hv {x}
      (Start.drop F v r {x} hη (Start.select F v r {x} (S.seed {x} 1 (fun _ => y))))) =
      Support.toSlot r (extend F r (S.lower.trans hv) {0}
        (Start.drop F (r/2) r {0} hη (S.column x y))) := by
  rw [S.seed_singleton,Start.Source.place,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Start.drop_include,move_drop,move_include]
  rw [extend,move_include,home_move]
  exact congrArg (Support.toSlot r) (extend_twice hv S.lower _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
