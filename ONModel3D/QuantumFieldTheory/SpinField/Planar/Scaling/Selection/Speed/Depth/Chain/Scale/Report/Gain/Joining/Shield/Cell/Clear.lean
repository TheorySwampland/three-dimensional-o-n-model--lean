module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Attach
import Mathlib.Tactic.Linarith

/-! A sphere away from the passive letters is unaffected by their point refinements or nested obstructions. Its site may be shared with a passive letter. -/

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
open Network.Flow.Room (of_fit tag)
open Trace.Component.Diamond (Gate Ready Natural)
open Transfer (openValue Values)
variable {q : Flow.Sphere} {n : ℕ} {W V : Values} {s : ℝ}
    {o' : Flow.Family}
open Trace.Component.Diamond (touched selected yielded)

def Away (F : Frame κ) (q : Flow.Sphere) (p : Flow.Family) :=
  ∀ j ∈ nodes p, F.protect*q.2.val + F.protect*j.last F.ratio.val <
    QFTInfra.Foundation.radius (q.1 - j.center)

namespace Away

variable (h : Away F q p) (hf : Fit F)
include h hf

theorem touches (hj : j ∈ nodes p) : (q,j) ∉ Touches F.protect := by
  intro hh
  exact (h j hj).not_ge (hh.2.trans (by
    change F.protect * j.first + q.2.val ≤ _
    rw [add_comm]
    exact add_le_add (le_mul_of_one_le_left q.2.property.le hf.one)
      (mul_le_mul_of_nonneg_left (j.first_le F.ratio_ge) (of_fit hf).pos.le)))

theorem never (g : Gate F q) : g.item ∉ nodes p := by
  intro hg
  have ha := h _ hg
  obtain ⟨he,_,hl,_⟩ := g.mark.bounds (of_fit hf)
  rw [he] at ha
  exact ha.not_ge (by
    linarith only [g.meets.2,mul_le_mul_of_nonneg_left hl (of_fit hf).pos.le,
      le_mul_of_one_le_left q.2.property.le hf.one])

variable (he : nodes z = nodes w ∪ nodes p)
include he

theorem clear (hw : tag (w,q) ∉ F.blocked) : tag (z,q) ∉ F.blocked := by
  intro hh
  obtain ⟨g,hg,_⟩ := selected hh
  rw [he] at hg
  exact hw (Gate.blocked (g := g) ((mem_union.mp hg).resolve_right (h.never hf g)))

theorem count (hw : Legal F.protect F.ratio.val w.2) (hz : Legal F.protect F.ratio.val z.2) :
    F.touched (tag (z,q)) = F.touched (tag (w,q)) := by
  rw [touched hf hw,touched hf hz,he,filter_union,
    filter_false_of_mem (fun i hi => h.touches hf hi),union_empty]

theorem changed (m : ℕ) :
    nodes (F.yielded m (tag (z,q))).1 = nodes (F.yielded m (tag (w,q))).1 ∪ nodes p := by
  rw [yielded,yielded,he,image_union]
  refine congrArg (((nodes w).image (Flow.yield F.protect (F.finer m) q)) ∪ ·) ?_
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rwa [Flow.yield,ite_eq_right (h.touches hf hj)]
  intro hi
  exact mem_image.mpr ⟨i,hi,by rw [Flow.yield,ite_eq_right (h.touches hf hi)]⟩

end Away

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
