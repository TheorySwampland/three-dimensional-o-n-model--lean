module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport an entire path of source profiles by reflection, dilation, and translation. All three operations use the same pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

open Critical Stress.Fixed
open Optics (Whole intensity result)
open Equator.Quiet.Profile.Insertion (Frame)

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a q w l : ℕ → ℝ} {C d h T : ℝ} {φ : ℝ → ℝ}
    (h₀ : Cloud.Route u F ν a q w l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hx : Mixed.Scalar u (Cloud.time F) (Reference.reading F a))
    (hd : 2 ≤ d)

structure Covariant (P : LengthPair) : Prop where
  reflect : ∀ p, Carries P (turn p) (scale p)
  dilate : ∀ r > (0:ℝ), Carries P (r • ·) (fun _ => r)

theorem covariant {P : LengthPair}
    (ht : ∀ p, Carries P (turn p) (scale p))
    (hm : ∀ t s : ℝ, 0 < s → Carries P (mapped t s 0 0) (multiplier t s 0 0)) :
    Covariant P := by
  refine ⟨ht,fun r hr => ?_⟩
  have h := hm (log r) 1 one_pos
  rwa [(dilation hr).1,(dilation hr).2] at h

def point (p : Point 2) (r : ℝ) (z : Point 2) := r • (turn p z - turn p 0)

def payment (p : Point 2) (r : ℝ) (z : Point 2) := r^6 * scale p 0 ^ 3 * scale p z ^ 3

theorem point_ne (hr : 0 < r) (p : Point 2) (hz : z ≠ 0) : point p r z ≠ 0 := by
  refine smul_ne_zero hr.ne' (sub_ne_zero.mpr fun he => hz ?_)
  simpa only [turn_twice] using congrArg (turn p) he

include h₀ hx hd

theorem carry (hc : Covariant (result A φ d)) (hr : 0 < r)
    (hp : p ≠ 0) (hz : z ≠ 0) (hz' : z ≠ p)
    {D E : Point 2 → ℝ} (hD : SmoothTest D) (hE : SmoothTest E)
    (he : ∀ x, x ≠ p → E (turn p x) = D x) (h t : ℝ) :
    result A φ d (background h+t • D) 0 z =
      payment p r z * result A φ d
        (place (turn p 0) r h + t • transfer (turn p 0) r E) 0 (point p r z) := by
  let L := background h+t • E
  have hg : ∀ x, 0 < scale p x → L (turn p x) =
      (background h+t • D) x + log (scale p x) := by
    intro x hv
    have hn : x ≠ p := fun hf => by simp [scale,hf,radius] at hv
    simp only [L,Pi.add_apply,background,Pi.smul_apply,smul_eq_mul,base_turn hn,he _ hn]
    ring
  have ht := hc.reflect p _ _ (varied hD h t) hg 0 z hz.symm
    (scale_pos hp.symm) (scale_pos hz')
  have hj : turn p 0 ≠ turn p z := fun hh => hz (by
    simpa only [turn_twice] using congrArg (turn p) hh.symm)
  have hf := hc.dilate r hr L (enlarge r L) (varied hE h t) (fun x _ => enlarge_eq hr L x)
    _ _ hj hr hr
  have hv : r • turn p 0 ≠ r • turn p z := by
    intro e
    apply point_ne hr p hz
    rw [point,smul_sub,e,sub_self]
  have hu := Optics.translation_eq A h₀.setup.top h₀.setup.free hx
    (whole hd hr (varied hE h t)) hv φ (enlarge r L)
  have hi : (place (turn p 0) r h + t • transfer (turn p 0) r E) =
      fun y => enlarge r L (r • turn p 0 + y) := by
    funext y
    simp only [L,place,enlarge,Pi.add_apply,Pi.smul_apply,transfer,smul_eq_mul]
    ring
  have hu' : result A φ d (fun y => enlarge r L (r • turn p 0 + y)) 0
      (r • turn p z - r • turn p 0) = result A φ d (enlarge r L) (r • turn p 0) (r • turn p z) := hu
  rw [hi,point,smul_sub,hu',hf,ht,payment]
  have ha := scale_pos hp.symm
  have hb := scale_pos hz'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
