module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
import Mathlib.Tactic.Ring

/-! Control a disjoint product with a transported old site record and newly registered graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History

open Network Network.Flow Spherical
open Spherical.Atlas (Space area)
open Spherical.Atlas.Gap (cover total mass density)
open Spherical.Mixed (Graph)
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric
open scoped Classical

variable {s t L D d : ℝ} {z : Space}

open Spherical.Projection.Registration (Model position pool_point pool_initial pool_length pool_count)
open Spherical.Projection.Registration.Patch (pair union)
open Real (exp)
variable {κ : Type} {F : Frame κ} {M : Model F} {ζ : ℝ}

namespace Cloud

variable {a b : Cloud} {g h : Graph} {A : ℝ}

theorem expanded (b : Cloud) (g h : Graph) (D : ℝ) :
    (b.add (actual (union g h))).cost D ≤ ((b.add (actual g)).add (actual h)).cost D := by
  apply dominate
  rintro (i|i)
  · exact ⟨.inl (.inl i),rfl,le_rfl⟩
  change Fin (union g h).word.1 at i
  obtain ⟨⟨j,i⟩,rfl⟩ := (position (Spherical.Projection.Registration.Patch.pair g h)).surjective i
  change ((b.add (actual g)).add (actual h)).Contains ((union g h).point (position (Spherical.Projection.Registration.Patch.pair g h) ⟨j,i⟩))
    ((union g h).initialScale (position (Spherical.Projection.Registration.Patch.pair g h) ⟨j,i⟩))
  erw [pool_point (Spherical.Projection.Registration.Patch.pair g h) j i,
    pool_initial (Spherical.Projection.Registration.Patch.pair g h) j i]
  cases j
  · exact ⟨.inl (.inr i),rfl,le_rfl⟩
  exact ⟨.inr i,rfl,le_rfl⟩

theorem joined {I : Type} {p : I → Space} {S : Finset I}
    (ha : Growth a b A) (hr : Retains b p s S)
    (hp : ∀ i, ‖p i‖ = 1) (hl : 0 ≤ L) (hs : 0 < s)
    (hd : D ≤ 1) (hD : (1+L)*D ≤ 1) (g : Graph)
    (hh : ∀ j, ∃ i ∈ S, dist (h.point j) (p i) ≤ L*s) :
    (b.add (actual (union g h))).cost D ≤ (a.add (actual g)).cost D + h.gap s +
      (A + S.card * shell L) := by
  have hc (i : ↥S) : (b.add (actual g)).Contains (p i) s := (hr i i.property).first _
  have hx (j : (actual h).I) : ∃ i : ↥S, dist ((actual h).point j) (p i) ≤ L*s := by
    obtain ⟨i,hi,he⟩ := hh j
    exact ⟨⟨i,hi⟩,he⟩
  have hu := offset (p := fun i : ↥S => p i) hc (fun i => hp i) hx hl hs hD
  rw [Fintype.card_coe] at hu
  refine ((expanded ..).trans hu).trans ?_
  refine (add_le_add (add_le_add (ha.bound _ D hd) le_rfl) le_rfl).trans_eq ?_
  change _ + h.gap s + _ = _
  ring

end Cloud

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History
end
