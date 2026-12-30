module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Aperture

/-! One regular face, with an inner radius much smaller than
either relay. Reparameterizing the outer radius does not change
a single site of the face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Recovery (location)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open NonGaussian (betaChi)
open Turn (center level size_limit level_limit face bandAt)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open Forward (Forecast Layout Split letter key letter_on key_measurable indexed_forecast)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι} {R : ℕ → Set Site}

open Turn (insideRadius outsideRadius closedWall openWall ring hole)

variable {V : Set (Point 2)}

def fine (w : ℝ) := w/16

def scale (w s : ℝ) := 4 * (outsideRadius w s / fine w - 3/2)

structure Design (Q : FieldLaw 2) (t w s : ℝ) : Prop where
  width : 0 < w
  room : 16*w < t
  regular : Turn.Regular Q w s
  inner : 0 < insideRadius w s
  tiny : insideRadius w s < w/64
  lower : 5*w/2 < outsideRadius w s
  upper : outsideRadius w s < 3*w

theorem design (Q : FieldLaw 2) (ht : 0 < t) : ∃ w s, Design Q t w s := by
  let w := t/32
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨s,hs,hr,hi,hd,_,ho⟩ := Turn.parameter Q hw (by positivity : 0 < w/64)
  refine ⟨w,s,hw,by unfold w; linarith,hr,hi,hd,?_,ho⟩
  unfold outsideRadius
  linarith only [mul_lt_mul_of_pos_right hs.1 hw,hw]

namespace Design

variable (f : Design Q t w s)
include f

theorem pos : 0 < t := by linarith only [f.width,f.room]

theorem fine_pos : 0 < fine w := div_pos f.width (by norm_num)

theorem radius : outsideRadius (fine w) (scale w s) = outsideRadius w s := by
  have hp := f.fine_pos
  unfold scale
  change (3/2+4*(outsideRadius w s / fine w - 3/2)/4)*fine w = _
  field_simp
  ring

theorem face_eq (h : Realizes ν S p u Q) :
    face h t (fine w) (scale w s) = face h t w s := by
  funext n
  ext x
  rw [Turn.mem_face,Turn.mem_face,f.radius]

theorem finite (h : Realizes ν S p u Q) : ∀ᶠ n in atTop, (face h t w s n).Finite := by
  have hw := f.width
  filter_upwards [Turn.face_small h f.pos hw f.upper,
    Forward.Region.inside h f.pos (by positivity : 0 < 4*w) (by linarith : 3*w < 4*w)]
    with n hn hb
  exact (Forward.Region.siteBox t u (4*w) n).finite_toSet.subset (hn.trans hb)

theorem away (hv : V ⊆ openWall t w) {z : Point 2} (hz : z ∈ V) :
    w/2 ≤ dist z (center t) := by
  by_contra! hh
  obtain ⟨h₁,h₂,h₃⟩ := Forward.Region.lateral hh
  rcases (hv hz).2.2 with hp|hp|hp
  · linarith only [(abs_lt.mp h₃).1,hp,f.room,f.width]
  · exact h₁.not_ge hp.le
  exact h₂.not_ge hp.le

def extra (h : Realizes ν S p u Q) (t w s : ℝ) (V : Set (Point 2)) (n : ℕ) :=
  Collar.table h V n \ face h t w s n

theorem narrow (h : Realizes ν S p u Q) (hv : V ⊆ openWall t w) :
    Aperture h t (fine w) (scale w s) (extra h t w s V) := by
  refine ⟨f.fine_pos,?_,?_,?_,?_,?_⟩
  · unfold fine
    linarith only [f.room,f.width]
  · rw [f.radius]
    unfold fine
    linarith only [f.lower,f.width]
  · rw [f.face_eq h]
    exact f.finite h
  · rw [f.face_eq h]
    exact .of_forall fun _ => Set.disjoint_left.mpr fun _ hx => hx.2
  exact .of_forall fun _ _ hx => (show 5*fine w/2 ≤ w/2 by
    unfold fine; linarith only [f.width]).trans (f.away hv hx.1)

theorem band_inside (h : Realizes ν S p u Q) (n : ℕ) :
    bandAt h t (fine w) (scale w s) n ⊆ ring h t w s n := by
  intro x hx
  have hh := hx.1
  rw [f.face_eq h] at hh
  by_contra hr
  have hz : x ∈ hole h t w s n := ⟨hh,hr⟩
  have he : insideRadius w s < fine w := by unfold fine; linarith only [f.tiny,f.width]
  exact hx.2 ⟨(Turn.mem_face.mp hh).1,(Turn.hole_small hz).1.trans_lt he,
    (Turn.hole_small hz).2.trans_lt he⟩

theorem gap (h : Realizes ν S p u Q) (n : ℕ) :
    ring h t w s n ⊆ (Collar.table h (ball (center t) (insideRadius w s/2)) n)ᶜ := by
  intro x hx he
  have hw := half_lt_self f.inner
  have hz := Forward.Region.lateral (Metric.mem_ball.mp he)
  have hi := Turn.central h (by linarith only [f.lower,f.tiny,f.width] :
    insideRadius w s < outsideRadius w s)
    (Turn.face_plane h _ _ _ n (Turn.ring_subset h _ _ _ n hx)) (hz.1.trans hw) (hz.2.1.trans hw)
  exact hi.2 hx

end Design
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
