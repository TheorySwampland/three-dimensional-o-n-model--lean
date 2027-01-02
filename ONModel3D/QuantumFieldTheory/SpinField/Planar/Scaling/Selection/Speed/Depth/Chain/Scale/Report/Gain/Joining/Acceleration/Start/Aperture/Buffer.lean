module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Packed
import Mathlib.Tactic.Linarith

/-! A remote graph separated from the assigned region by its endpoint radii has only remote labels in the common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical


open Network.Flow.Mark (token word_join)
open Spherical Spherical.Mixed
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Critical (Spacing)
variable {κ J : Type} [CommRing J] {F : Network.Flow.Frame κ}
    {Ω : Set (Point 2)} {O v w : Family}
local notation "ρ" => QFTInfra.Foundation.radius
local notation "R" => remoteSpace J F Ω O

open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated)
open Spherical.Projection.Registration.Patch.Cut (left right Packed OpenAt)
variable {z : Atlas.Space} (hz : ‖z‖ = 1) {g : Graph} {M : Model F}
    (hf : Fit F) (hv : Packed M (Graph.single z hz O)) (hg : Packed M g)
    (hs : Separated M (Graph.single z hz O) g) (hc : OpenAt M z g)
local notation "G₀" => Graph.single z hz O

def Buffer (F : Frame κ) (z : Atlas.Space) (Ω : Set (Point 2)) (g : Graph) : Prop :=
  ∀ i, ∃ ε > 0, ∀ y ∈ Ω,
    8 * g.finalScale F.ratio.val i + ε ≤ dist (Atlas.chart z y) (g.point i)

theorem contract (z : Atlas.Space) (x y : Point 2) :
    dist (Atlas.chart z x) (Atlas.chart z y) ≤ ρ (x-y) := by
  rw [Atlas.chart_dist]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
    ((mul_le_of_le_one_right (Atlas.unit_pos _).le (Atlas.unit_le _)).trans (Atlas.unit_le _)))

include hf hv in
theorem within (i : Fin O.1) {x : Point 2}
    (h : ρ (x-(O.2 i).center) ≤ F.protect * (O.2 i).last F.ratio.val) :
    dist (Atlas.chart z x) ((G₀).point i) ≤ M.guard*(G₀).finalScale F.ratio.val i := by
  have hp := (Graph.final_pos (g := G₀) F.ratio_ge i).le
  have hl := Spherical.Projection.Registration.Patch.Cut.guard hf M
  have he : 2*F.protect ≤ M.guard := by linarith only [hl,hf.one]
  have hi := (mul_le_mul_of_nonneg_right he hp).trans (hv.internal i)
  change 2*F.protect*(G₀).finalScale F.ratio.val i ≤
    dist (Atlas.chart z (O.2 i).center) (-z) at hi
  rw [Graph.chart_pole hz,mul_assoc] at hi
  have hr := mul_nonneg hf.pos.le hp
  refine (Graph.nearby hz hr (le_of_mul_le_mul_left hi (by norm_num)) ?_).trans ?_
  · change _ ≤ F.protect * (Atlas.unit (O.2 i).center * (O.2 i).last F.ratio.val)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (Atlas.unit_pos _).le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he hp

variable (hb : Buffer F z Ω g)

include hf hv hs hb in
theorem far_of_close (i : Fin g.word.1) {x : Point 2}
    (h : dist (Atlas.chart z x) (g.point i) ≤ 8*g.finalScale F.ratio.val i) :
    Far F Ω O x := by
  constructor
  · obtain ⟨ε,hε,hh⟩ := hb i
    refine ⟨ε,hε,fun y hy => ?_⟩
    linarith only [contract z y x,h,hh y hy,dist_triangle (Atlas.chart z y) (Atlas.chart z x) (g.point i)]
  intro j
  by_contra! hx
  have he : 8 ≤ M.guard := by
    linarith only [Spherical.Projection.Registration.Patch.Cut.guard hf M,hf.one]
  rw [Network.Flow.radius_flip] at hx
  have h₁ := within hz hf hv j hx
  exact (hs j i).not_ge ((dist_triangle _ (Atlas.chart z x) _).trans
    (add_le_add ((dist_comm ..).le.trans h₁)
      (h.trans (mul_le_mul_of_nonneg_right he (Graph.final_pos F.ratio_ge i).le))))

include hb in
theorem Buffer.avoids (y : Point 2) (hy : y ∈ Ω) (i : Fin g.word.1) :
    2 * g.finalScale F.ratio.val i ≤ dist (Atlas.chart z y) (g.point i) := by
  obtain ⟨ε,hε,h⟩ := hb i
  linarith only [hε,h y hy,Graph.final_pos (g := g) F.ratio_ge i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
