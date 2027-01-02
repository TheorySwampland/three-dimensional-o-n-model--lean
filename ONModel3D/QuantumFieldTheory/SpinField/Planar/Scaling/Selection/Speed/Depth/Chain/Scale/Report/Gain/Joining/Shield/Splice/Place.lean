module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An auxiliary grid localizes each old leg individually. The center of a fresh cell is still an exact grid point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}

def mark (i : Site) := (12:ℕ) • i

theorem center (r : ℝ) (i : Site) : (r/12) • embed (mark i) = r • embed i := by
  rw [mark,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← mul_smul]
  norm_num

def sites (r : ℝ) (w : Flow.Family) : Finset Site :=
  univ.image fun j => site (r/12) (WithLp.toLp 2 (w.2 j).center)

theorem Short.cover (h : Short F r w) (hr : 0 < r)
    (hw : Carrier F u r X w) (hs : r/3 ≤ s) : Carrier F s (r/12) (sites r w) w := by
  refine ⟨hw.1,hw.2.1,fun j => ?_⟩
  let y := WithLp.toLp 2 (w.2 j).center
  have hy := Local.site_near (show 0 < r/12 by linarith only [hr]) y
  refine ⟨site (r/12) y,mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
  dsimp only [y,WithLp.ofLp_toLp] at hy ⊢
  linarith only [h j,hy,hr,hs]

theorem mark_carrier (F : Frame κ) (s r : ℝ) (i : Site) (w : Flow.Family) :
    Carrier F s (r/12) {mark i} w ↔ Carrier F s r {i} w := by
  simp only [Carrier,mem_singleton,exists_eq_left,center]

theorem mark_remote (F : Frame κ) (s r : ℝ) (i : Site) (w : Flow.Family) :
    Remote F s (r/12) {mark i} w ↔ Remote F s r {i} w := by
  simp only [Remote,mem_singleton,forall_eq,center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
