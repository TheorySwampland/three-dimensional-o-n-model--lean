module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Specialize the comparison to the native plane words registered in the cap problem. Their original units are retained, and no exceptional point is removed from the physical pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Lens (View Away)
open Atlas (north north_norm)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U R : ℝ} {v : View F c r}
    {M : Model F} {g h : Graph}

structure Native (g : Graph) : Prop where
  plain : Plain g.word
  pole_eq : ∀ i, g.pole i = Atlas.north

def pins (g : Graph) : Fin g.word.1 → Leg := fun i => (g.word.2 i).pin

theorem Native.present (hg : Native g) : g.place north = g.word := by
  have he : (g.place north).2 = g.word.2 := by
    funext i
    change Fin g.word.1 at i
    change Mixed.item (g.pole i) north (g.word.2 i) = _
    rw [hg.pole_eq i,Mixed.item_self]
  exact congrArg (fun u : Fin g.word.1 → Item => (⟨g.word.1,u⟩ : Network.Flow.Family)) he

theorem Native.outside (hn : Native g) (hu : 0 < U) (hg : Away v M U R g)
    (i : Fin g.word.1) : Outside c r (pins g i) := by
  have hm := Lens.margin_pos F
  have hd : 2 < Lens.depth F U := by
    rw [Lens.depth,lt_div_iff₀ hm]
    linarith only [Lens.margin_le F,mul_pos hu F.period_pos]
  have h₀ : (pins g i).1 = (g.word.2 i).center := by
    unfold pins
    cases g.word.2 i <;> rfl
  have ht := dist_triangle (g.point i) (Atlas.chart north c) (-v.axis)
  have hp : g.point i = Atlas.chart north (pins g i).1 := by rw [Graph.point,hn.pole_eq,h₀]
  have hh : dist (g.point i) (Atlas.chart north c) ≤ QFTInfra.Foundation.radius ((pins g i).1-c) := by
    rw [hp]
    exact Atlas.chart_short ..
  rw [dist_comm (Atlas.chart north c)] at ht
  unfold Outside
  linarith only [hg.remote i,ht,hh,v.near,mul_lt_mul_of_pos_right hd v.pos]

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)

set_option maxHeartbeats 900000 in
theorem Native.state (hn : Native g) (hf : Fit F) (hg : Away v M U R g) :
    g.state v.axis b p.L p.D F = Mixed.lift ℝ north v.axis (product (pins g)) := by
  have hc := Projection.MarkStep.Top.own (M := M) hg.full.internal hn.pole_eq
  have hd : g.Clearance (M.guard/2) F.ratio.val v.axis := by
    intro i
    linarith only [hg.clear i,dist_nonneg (x := g.point i) (y := -v.axis)]
  have hu := Mixed.Magnetic.Raw.agree p.exchangeable p.continuous p.conformal north_norm v.norm_axis
  have he := Graph.carries_state b p.D hf hg.full.safety M.spacing hg.full.internal
    north_norm hc v.norm_axis hd hu
  have hl := Projection.Registration.Patch.Cut.legal hf hg.full.toPacked north_norm hc
  rw [hn.present] at hl
  have h₀ : g.state north b p.L p.D F = product (pins g) := by
    rw [Graph.ordinary _ _ b p.L p.D F hn.pole_eq,hn.present,b.plain p.L p.D hf hl hn.plain]
    rfl
  rw [← h₀]
  exact he.2.symm

set_option maxHeartbeats 1000000 in
theorem linked (hf : Fit F) (hu : 0 < U)
    (ha : Native g) (hb : Native h) (hg : Away v M U R g) (hh : Away v M U R h) :
    Lens.linked p v g h = p.L (product (pins g) * product (opposite c r ∘ pins h)) := by
  rw [Lens.linked,ha.state p hf hg,hb.state p hf hh]
  exact compare p v Lens.equator_norm (show Lens.equator 3 = 0 from rfl)
    (ha.outside hu hg) (hb.outside hu hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
