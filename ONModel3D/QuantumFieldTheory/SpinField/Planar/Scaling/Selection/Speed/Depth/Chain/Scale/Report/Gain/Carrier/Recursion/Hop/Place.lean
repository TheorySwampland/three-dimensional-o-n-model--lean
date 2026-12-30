module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Answer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial state is contracted and moved to a point of the unit ball,
and read again from the outside. The readings of lowest vectors only see
the contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote chamber_mem remote_mem)
open Selection.Letter.Packet.Low (answer answer_local answer_move)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
local notation "G" => magneticExtension (normalizedKernel Q)

private theorem radius_triangle (x y : Point 2) : radius x ≤ radius (x-y)+radius y := by
  simpa only [Geometry.interaction_radius] using _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Plane.radius_sub x y

/-- The chamber around a point lies in the unit ball. -/
theorem chamber_unit {x : Point 2} {r : Spacing} (hx : radius x+r.val ≤ 1) :
    chamber x r ⊆ chamber 0 unit := by
  intro y hy
  change radius (y-0) < 1
  rw [sub_zero]
  have h₁ : radius (y-x) < r.val := hy
  linarith only [radius_triangle y x,h₁,hx]

theorem remote_unit {x : Point 2} {r : Spacing} (hx : radius x+r.val ≤ 1) :
    remote 0 unit ⊆ remote x r := by
  intro y hy
  have h₁ : 1 < radius (y-0) := hy
  rw [sub_zero] at h₁
  change r.val < radius (y-x)
  linarith only [radius_triangle y x,h₁,hx]

include s in
theorem interior_unit {x : Point 2} {r : Spacing} (hx : radius x+r.val ≤ 1) {F : Radial.Ambient Q}
    (hF : F ∈ Radial.interior Q x r) : F ∈ Radial.interior Q 0 unit :=
  (chamber_mem s ..).mpr (((chamber_mem s ..).mp hF).mono (info_mono (chamber_unit hx)))

/-- A vector read from outside the unit ball depends only on its reading
from outside any ball which contains its support. -/
theorem inward_congr {x : Point 2} {r : Spacing} (hx : radius x+r.val ≤ 1)
    {F F' : Radial.Ambient Q} (hF : F ∈ Radial.interior Q x r) (hF' : F' ∈ Radial.interior Q x r)
    (he : Radial.inward s x r ⟨F,hF⟩ = Radial.inward s x r ⟨F',hF'⟩) :
    Radial.inward s 0 unit ⟨F,interior_unit s hx hF⟩ =
      Radial.inward s 0 unit ⟨F',interior_unit s hx hF'⟩ := by
  refine ext s fun a => ?_
  let Y := outside s unit a
  have hY : Y.val ∈ Radial.exterior s x r :=
    (remote_mem s ..).mpr (((remote_mem s ..).mp Y.property).mono (info_mono (remote_unit hx)))
  have h₁ (P : Radial.interior Q 0 unit) : ⟪Radial.inward s 0 unit P,atom Q Δ a⟫ = ⟪P.val,Y.val⟫ :=
    (Radial.inward_inner s 0 unit P a).symm
  have h₂ (P : Radial.interior Q x r) :
      ⟪P.val,Y.val⟫ = ⟪Radial.inward s x r P,Radial.outward s x r ⟨Y.val,hY⟩⟫ :=
    Radial.pairing s x r P ⟨Y.val,hY⟩
  rw [h₁,h₁]
  exact (h₂ ⟨F,hF⟩).trans ((congrArg (⟪·,_⟫) he).trans (h₂ ⟨F',hF'⟩).symm)

/-- Contract by `r`, move to `x`, and read from outside the unit ball. -/
def hop (x : Point 2) (r : Spacing) (hx : radius x+r.val ≤ 1) : space Q Δ →L[ℝ] space Q Δ :=
  (Radial.inward s 0 unit).comp ((chart s h x r).toContinuousLinearMap.codRestrict _
    fun z => interior_unit s hx (chart_inside s x r h z))

theorem hop_apply (x : Point 2) (r : Spacing) (hx : radius x+r.val ≤ 1) (z : space Q Δ) :
    hop s h x r hx z = Radial.inward s 0 unit
      ⟨chart s h x r z,interior_unit s hx (chart_inside s x r h z)⟩ := rfl

theorem hop_norm (x : Point 2) (r : Spacing) (hx : radius x+r.val ≤ 1) (z : space Q Δ) :
    ‖hop s h x r hx z‖ ≤ ‖z‖ :=
  (Radial.inward_norm s 0 unit _).trans_eq ((chart s h x r).norm_map z)

/-- A state of a smaller ball is first contracted in place. -/
theorem hop_flow {x : Point 2} {r R : Spacing} {t : ℝ} (ht : UnitRadius t) (hr : r.val = R.val*t)
    (hx : radius x+R.val ≤ 1) (hx' : radius x+r.val ≤ 1) (z : space Q Δ) :
    hop s h x r hx' z = hop s h x R hx (flow G Δ t z) := by
  let T : Spacing := ⟨t,ht.1⟩
  have hF : chart s h x r z ∈ Radial.interior Q x R := Stress.Shear.Net.Law.localSpace_mono _ _
    (show r.val ≤ R.val by rw [hr]; exact mul_le_of_le_one_right R.property.le ht.2)
    (chart_inside s x r h z)
  have h₁ := Radial.nested s x (r := r) (R := R) (t := T) hr ht.2 ⟨chart s h x r z,chart_inside s x r h z⟩
  exact inward_congr s hx hF (chart_inside s x R h _)
    (h₁.trans ((congrArg (flow G Δ t) (chart_inward s x r h z)).trans (chart_inward s x R h _).symm))

/-- The reading of a lowest vector of energy `d` is multiplied by `r^d`. -/
theorem hop_lowest {u : space Q Δ} (hu : Eigen G Δ d u) (hl : Lowest u) (x : Point 2) (r : Spacing)
    (hx : radius x+r.val ≤ 1) (z : space Q Δ) : ⟪u,hop s h x r hx z⟫ = r.val^d*⟪u,z⟫ := by
  let F := chart s h 0 r z
  have hF : F ∈ Radial.interior Q 0 r := chart_inside s 0 r h z
  have he : Annulus.Symmetry.Physical.Translation.shift s x F = chart s h x r z := (place_shift s x r (realize s h z)).symm
  have hm : Annulus.Symmetry.Physical.Translation.shift s x F ∈ Radial.interior Q 0 unit :=
    he ▸ interior_unit s hx (chart_inside s x r h z)
  have h₁ := answer_move s h hu hl x hF hm
  have h₂ := answer_local s h (d := d) u unit ⟨Annulus.Symmetry.Physical.Translation.shift s x F,hm⟩
  have h₃ := answer_local s h (d := d) u r ⟨F,hF⟩
  rw [show unit.val = 1 from rfl,Real.one_rpow,one_mul] at h₂
  have h₄ : Radial.inward s 0 unit ⟨Annulus.Symmetry.Physical.Translation.shift s x F,hm⟩ = hop s h x r hx z :=
    congrArg (Radial.inward s 0 unit) (Subtype.ext he)
  rw [← h₄,← h₂]
  refine h₁.trans (h₃.trans ?_)
  rw [show Radial.inward s 0 r ⟨F,hF⟩ = z from chart_inward s 0 r h z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
end
