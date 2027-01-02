module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Support
import Mathlib.Tactic.Linarith

/-! A whole local support can use two prescribed poles at once, even if
a distant spectator is outside the second chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Network Network.Flow
open Network.Flow.Mark (Space Book)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Magnetic (allowed Compatible)
open Spherical.Projection.Registration (Model)
open Spherical.Atlas (Cell)
open Shield.Frontier.Letter.Activation.Record.Arc
open Filter MeasureTheory Finset
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {S : Finset (Cell n)} {p : Cell n} {r : ℝ}
    {z w : Atlas.Space} {g : Graph}

local notation "D" => (1/(n:ℝ))
local notation "V" => Surface.Chart M n

theorem close_clearance (hv : M.Valid Cell.center D (insert p S) g)
    (hr : 0 ≤ r) (hs : ∀ q ∈ S, dist q.center p.center ≤ r)
    (hz : ‖z‖ = 1) (hd : M.radius*D + r + dist p.center z ≤ 1) :
    g.Clearance (M.guard/2) F.ratio.val z := by
  intro i
  obtain ⟨q,hq,h₁⟩ := M.location (p := Cell.center) (s := D) (S := insert p S) ⟨g,hv⟩ i
  have h₂ : dist q.center p.center ≤ r := by
    rcases mem_insert.mp hq with h|h
    · rwa [h,dist_self]
    exact hs q h
  have h₃ : dist z (-z) = 2 := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,hz]
    norm_num
  have h₄ := dist_triangle z (g.point i) (-z)
  rw [dist_comm z (g.point i),h₃] at h₄
  linarith only [hr,hd,h₁,h₂,h₄,Mixed.Pocket.radius_bound hv i,
    dist_triangle (g.point i) q.center p.center,dist_triangle (g.point i) p.center z,
    dist_nonneg (x := p.center) (y := z)]

def DualClearance (M : Model F) (S : Finset (Cell n)) (z w : Atlas.Space) : Prop :=
  ∀ g : Graph, M.Valid Cell.center (1/(n:ℝ)) S g →
    g.Clearance (M.guard/2) F.ratio.val z ∧ g.Clearance (M.guard/2) F.ratio.val w

theorem close_both (hr : 0 ≤ r) (hs : ∀ q ∈ S, dist q.center p.center ≤ r)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hd : M.radius*D + r + dist p.center z ≤ 1)
    (he : M.radius*D + r + dist p.center w ≤ 1) :
    DualClearance M (insert p S) z w :=
  fun _ hv => ⟨close_clearance hv hr hs hz hd,close_clearance hv hr hs hw he⟩

theorem DualClearance.allowed {J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (h : DualClearance M S z w)
    (b : Book κ) (L : Space J →ₗ[J] J) (D₀ : Module.End J (κ → J))
    (hL : Compatible L (Mixed.induced L z w) z w)
    (hF : Fit F) (hv : M.Valid Cell.center D S g) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    g.state z b L D₀ F ∈ Mixed.Magnetic.allowed J z w :=
  (Graph.carries_state b D₀ hF hv.2.1 M.spacing hv.2.2.1 hz
    (h _ hv).1 hw (h _ hv).2 hL).1

theorem chart_support (M : Model F) (S : Finset (Cell n)) :
    MeasurableSet {v : Surface.Chart M n | M.Valid Cell.center D S v.val} :=
  (M.measurable_valid Cell.center D S).preimage measurable_subtypeVal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
