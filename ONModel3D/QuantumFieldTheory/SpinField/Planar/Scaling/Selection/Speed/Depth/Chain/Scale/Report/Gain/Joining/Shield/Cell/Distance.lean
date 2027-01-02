module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Cap
import Mathlib.Tactic.Linarith

/-! The passive component does not alter the integration domain or the chosen radius at any point with the requisite clearance. -/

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
open Trace.Component.Diamond (order selected drop_added inside_same outside_added)
open Passage (SiteInput)
open Transfer (localValue)
open Trace.Component (points)
open Trace.Component.Region (domain_iff cap_lower pit_le)
open Transfer.Bulk (ball display)
variable {Q : Site → Values}

def Distant (F : Frame κ) (b : ℝ) (y : Space) (p : Flow.Family) :=
  ∀ j ∈ nodes p, F.protect*b + F.protect*j.last F.ratio.val <
    QFTInfra.Foundation.radius (WithLp.ofLp y-j.center)

namespace Distant

variable (h : Distant F b y p) (hf : Fit F) (hb : Size F u r b)
include h hf hb

theorem away (T : Tuning κ) (w : Flow.Family) :
    Away F (ball F T b w y) p := by
  intro j hj
  exact lt_of_le_of_lt (add_le_add_left
    (mul_le_mul_of_nonneg_left
      ((Local.tone_le F (Transfer.Bulk.bound_one F T) hb.positive w y).trans
        (Local.cap_le b w y)) (of_fit hf).pos.le) _) (h j hj)

theorem far (hj : j ∈ nodes p) :
    b < QFTInfra.Foundation.radius (WithLp.ofLp y - j.center) ∧
    j.first < QFTInfra.Foundation.radius (WithLp.ofLp y - j.center) := by
  have h₁ := le_mul_of_one_le_left hb.positive.le hf.one
  have h₂ := (j.first_le F.ratio_ge).trans
    (le_mul_of_one_le_left (j.last_pos F.ratio_ge).le hf.one)
  constructor <;> linarith only [h _ hj,h₁,h₂,hb.positive,j.first_pos]

variable (he : nodes z = nodes w ∪ nodes p)
include he

theorem domain (T : Tuning κ) :
    (z,y) ∈ Transfer.Bulk.domain F T ↔ (w,y) ∈ Transfer.Bulk.domain F T := by
  rw [domain_iff,domain_iff,points,points,he,filter_union]
  refine ⟨fun h i hi => h i (mem_union_left _ hi),fun h₀ i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact h₀ _ hi
  exact (pit_le F T i).trans (h.far hf hb (mem_filter.mp hi).1).2.le

theorem cap_eq : cap b z y = cap b w y := by
  apply le_antisymm
  · refine cap_lower (Local.cap_le ..) fun i hi => ?_
    have hi' : i ∈ nodes z := he.symm ▸ mem_union_left _ hi
    obtain ⟨j,rfl⟩ := mem_nodes.mp hi'
    exact Transfer.Bulk.capped b j y
  refine cap_lower (Local.cap_le ..) fun i hi => ?_
  rw [he] at hi
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨j,rfl⟩ := mem_nodes.mp hi
    exact Transfer.Bulk.capped b j y
  exact (Local.cap_le ..).trans ((h.far hf hb hi).1.le.trans (le_max_left ..))

theorem ball_eq (T : Tuning κ) : ball F T b z y = ball F T b w y := by
  rw [ball,ball,Local.tone,Local.tone,h.cap_eq hf hb he]

end Distant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
