module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Annulus
import Mathlib.Tactic.Linarith

/-! Two tilted planes cover a thin opening next to a straight edge.
The null step between them gives a nested pair of advances. In each
plane the cost is that of an aperture of quadratic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Loop.Time
open Capped (TiltMotion)

variable {t : ℕ → ℝ} {V : Filter Light.Index} {m : ℝ}

/-- A test confined to the band of height h outside the central box. -/
def Remote (B : Set ℂ) (a m h : ℝ) : Prop := ∀ z ∈ B, |z.im| < h ∧ a+16*m < |z.re|

namespace Margin

variable (q : Lower.Source G t V) (d : Margin a m h r)
include q d

theorem front [TopologicalSpace.SeparableSpace H] (hb : IsOpen B) (he : Remote B a m h) :
    Advance G.vacuum (G.net.cut 0) (G.net.cut (edge a m h)) (planeNet G.net B)
      (fee G (a+10*m) (a+12*m) (r*(3*h))) := by
  let v := Pressure.Opening.motion q.motion d.pos
  refine tilted_advance q v (by linarith only [d.gap]) (by linarith only [d.size,d.gap])
    (fun _ hz => d.top_left hz.2.1) (fun _ hz => d.bottom_left hz.2.2) hb
    (fun y hy _ hz => d.project_left (he _ hy).1 (he _ hy).2 hz)
    (G.net.mono (region_anti d.edge_le)) ?_
  have hi : IsOpen {x : ℝ | |x| < a+10*m} := isOpen_lt continuous_id.abs continuous_const
  have hu : develop univ = univ := Set.eq_univ_of_forall (fun _ => subset_univ _)
  have hs := Pressure.Opening.cover q.motion q.horizontal q.propagate
    (g := edge a m h) (D := 3*h) d.pos d.small.le hi isOpen_univ
    (by linarith only [d.thick]) (fun x => by linarith only [d.le_edge x,d.thick])
    (fun _ hx _ hy => d.edge_local hx hy)
  rw [hu,inter_univ,inter_univ] at hs
  rw [panel,v.window (strip_open _ _ _)]
  exact hs

theorem rear_cover (v : TiltMotion G.net G.vacuum (inv_pos.mpr d.pos) (-(2*h))) :
    planeNet G.net (strip a (-h) 0) ≤
      join (G.net.cut (edge a m h)) (panel v (strip (a+3*m) (-(r*(3*h))) 0)) := by
  have hi : planeNet G.net (strip a (-h) 0) ≤
      panel v (strip (a+3*m) (-(r*(3*h))) (a+5*m)) :=
    le_panel q v (strip_open _ _ _) (strip_open _ _ _) fun _ hy _ hz => d.project_near hy hz
  refine hi.trans ((panel_split q v _ _ _).trans (join_mono ?_ le_rfl))
  refine panel_le q v (isOpen_region _) (strip_open _ _ _) fun z hz => ?_
  exact d.top_right (hz.1.trans (by linarith only [d.gap])) hz.2.1

theorem cross [TopologicalSpace.SeparableSpace H] (hb : IsOpen B) (he : Remote B a m h)
    (ha : A ⊆ strip a (-h) 0) :
    Advance G.vacuum (G.net.cut 0) (join (G.net.cut 0) (planeNet G.net A)) (planeNet G.net B)
      (fee G (a+10*m) (a+12*m) (r*(3*h)) + fee G (a+3*m) (a+5*m) (r*(3*h))) := by
  obtain ⟨v⟩ := Capped.tilt_motion q.motion.system rfl (Lower.Scale.boosts q.motion)
    (inv_pos.mpr d.pos) (-(2*h))
  have h₁ := d.front q hb he
  have h₂ := tilted_advance q v (w := a+3*m) (W := a+5*m)
    (by linarith only [d.gap]) d.size.le
    (f := edge a m h) (fun _ hz => d.top_right hz.1 hz.2.1)
    (fun _ hz => d.bottom_right hz.2.2) hb
    (fun _ hy _ hz => d.project_right (he _ hy).1 (he _ hy).2 hz)
    (le_join_left _ _) le_rfl
  have h₃ := h₁.trans h₂ (vacuum q.unit)
  exact h₃.restrict (vacuum q.unit) (le_join_left _ _)
    (join_le.mpr ⟨h₃.mono,(q.planar.isotone ha).trans (d.rear_cover q v)⟩)

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
