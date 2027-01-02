module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Core
import Mathlib.Tactic.Linarith

/-! The old carrier stays outside a fresh cell with enough room for a core insertion. The condition on an arbitrary incoming family is measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}

def Moat (F : Frame κ) (r u v : ℝ) (i : Site) (w : Flow.Family) :=
  ∀ j ∈ nodes w, v + 4 * margin r u v + F.protect * j.last F.ratio.val <
    ‖j.center - r • embed i‖

theorem measurable_moat (F : Frame κ) (r u v : ℝ) (i : Site) :
    MeasurableSet {w : Flow.Family | Moat F r u v i w} := by
  have he (w : Flow.Family) : Moat F r u v i w ↔
      ∀ j, v + 4*margin r u v + F.protect * (w.2 j).last F.ratio.val <
        ‖(w.2 j).center - r • embed i‖ := by
    constructor
    · exact fun h j => h _ (mem_nodes.mpr ⟨j,rfl⟩)
    rintro h x hx
    obtain ⟨j,rfl⟩ := mem_nodes.mp hx
    exact h j
  simp only [he]
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet {a : Fin n → Item | ∀ j,
    v + 4*margin r u v + F.protect * (a j).last F.ratio.val <
      ‖(a j).center - r • embed i‖}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt (measurable_const.add (measurable_const.mul
      ((Item.measurable_last _).comp (measurable_pi_apply j))))
      (((Item.measurable_center.comp (measurable_pi_apply j)).sub measurable_const).norm)

theorem moat (hr : 0 < r) (hw : Carrier F u r X w) (hi : i ∉ X) :
    Moat F r u v i w := by
  intro j hj
  obtain ⟨l,rfl⟩ := mem_nodes.mp hj
  obtain ⟨k,hk,hd⟩ := hw.2.2 l
  have ht := norm_sub_le_norm_sub_add_norm_sub (r • embed k) (w.2 l).center (r • embed i)
  rw [← smul_sub,norm_smul_of_nonneg hr.le,norm_sub_rev (r • embed k)] at ht
  have hl := le_mul_of_one_le_right hr.le
    (Acceleration.Start.spacing (show k ≠ i from fun h => hi (h ▸ hk)))
  unfold margin
  linarith only [hl,ht,hd]

theorem Moat.thick (h : Moat F r u v i w) (hg : u+v < r) :
    Trace.Component.Remote F (v+3*margin r u v) r {i} w := by
  intro k hk x hx
  rw [mem_singleton.mp hk]
  linarith only [h x hx,margin_pos hg]

theorem Moat.gap (h : Moat F r u v i w) (hy : y ∈ core r u v i) (hj : j ∈ nodes w) :
    2*margin r u v + F.protect * j.last F.ratio.val <
      QFTInfra.Foundation.radius (WithLp.ofLp y - j.center) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub j.center (WithLp.ofLp y) (r • embed i)
  rw [norm_sub_rev j.center (WithLp.ofLp y)] at ht
  change ‖WithLp.ofLp y - r • embed i‖ < v + 2*margin r u v at hy
  exact lt_of_lt_of_le (by linarith only [ht,hy,h j hj])
    (Current.Multiple.norm_le_radius _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
