module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Gap
import Mathlib.Tactic.Linarith

/-! A previously active diagram does not remove any point of a fresh core from the integration domain and contributes no reduction to its upper radius. -/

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


namespace Moat

variable (h : Moat F r u v i w) (hf : Fit F)
include h hf

theorem domain (hg : u+v < r) (hy : y ∈ core r u v i) (T : Tuning κ) :
    (w,y) ∈ Transfer.Bulk.domain F T := by
  rw [Trace.Component.Region.domain_iff]
  intro j hj
  have hu := (j.first_le F.ratio_ge).trans
    (le_mul_of_one_le_left (j.last_pos F.ratio_ge).le hf.one)
  apply (Trace.Component.Region.pit_le F T j).trans
  linarith only [h.gap hy (mem_filter.mp hj).1,hu,margin_pos hg]

theorem cap (hb : Size F u r b) (hgap : F.protect * b ≤ margin r u v)
    (hy : y ∈ core r u v i) : Local.cap b w y = b := by
  refine le_antisymm (Local.cap_le ..) (Trace.Component.Region.cap_lower le_rfl fun j hj => ?_)
  apply le_max_of_le_left
  have h₁ := le_mul_of_one_le_left hb.positive.le hf.one
  have h₂ := mul_pos (Room.of_fit hf).pos (j.last_pos F.ratio_ge)
  linarith only [h.gap hy hj,hgap,h₁,h₂,hb.positive]

theorem tone (hb : Size F u r b) (hgap : F.protect * b ≤ margin r u v)
    (hy : y ∈ core r u v i) (T : Tuning κ) :
    Local.tone F (Transfer.Bulk.bound F T) b w y =
      F.tone (F.octave (b / Transfer.Bulk.bound F T)) := by
  rw [Local.tone,h.cap hf hb hgap hy]

end Moat

theorem edge_gap (hw : Carrier F v r {i} p)
    (hy : y ∉ core r u v i) (hj : j ∈ nodes p) :
    2*margin r u v + F.protect * j.last F.ratio.val <
      QFTInfra.Foundation.radius (WithLp.ofLp y-j.center) := by
  obtain ⟨l,rfl⟩ := mem_nodes.mp hj
  obtain ⟨i',hi',hx⟩ := hw.2.2 l
  rw [mem_singleton.mp hi'] at hx
  have ht := norm_sub_le_norm_sub_add_norm_sub (WithLp.ofLp y) (p.2 l).center (r • embed i)
  change ¬‖WithLp.ofLp y - r • embed i‖ < v+2*margin r u v at hy
  exact lt_of_lt_of_le (by linarith only [ht,not_lt.mp hy,hx]) (Current.Multiple.norm_le_radius _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
