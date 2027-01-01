module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Carry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chart changes include every positive dilation. Its transported optical background is integrable in the new coordinates. -/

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

open Optics (intensity Whole)

def background (h : ℝ) (x : Point 2) := Motion.base x + h

def enlarge (r : ℝ) (L : Point 2 → ℝ) (x : Point 2) := L (r⁻¹ • x) + log r

def place (v : Point 2) (r h : ℝ) (x : Point 2) := enlarge r (background h) (r • v + x)

def transfer (v : Point 2) (r : ℝ) (D : Point 2 → ℝ) (x : Point 2) :=
  D (r⁻¹ • (r • v + x))

theorem base_round (h : ℝ) : Round (background h) := by
  rw [Round,show background h - Motion.base = (fun _ => h) by
    funext x; simp [background]]
  exact SmoothTest.const h

theorem varied {D : Point 2 → ℝ} (hd : SmoothTest D) (h t : ℝ) :
    Round (background h + t • D) := by
  rw [Round,add_sub_right_comm]
  exact SmoothTest.add (base_round h) (hd.mul t)

theorem dilation (hr : 0 < r) :
    mapped (log r) 1 0 0 = (r • ·) ∧ multiplier (log r) 1 0 0 = fun _ => r := by
  have he : chartScale (log r) 1 0 = r := by
    simp [chartScale,exp_shiftTime _ zero_le_one,Motion.D,Motion.Q,quadratic,radius,exp_log hr]
  constructor <;> funext x <;> simp [mapped,multiplier,path,denominator,he]

theorem enlarge_eq (hr : 0 < r) (L : Point 2 → ℝ) (x : Point 2) :
    enlarge r L (r • x) = L x + log r := by
  rw [enlarge,inv_smul_smul₀ hr.ne']

theorem whole {d : ℝ} (hd : 2 ≤ d) (hr : 0 < r)
    {L : Point 2 → ℝ} (hL : Round L) : Whole (intensity d (enlarge r L)) := by
  have he := Decay.optical_mapped (log r) one_pos 0 0
  rw [(dilation hr).1,(dilation hr).2] at he
  exact he d hd L _ hL (fun x _ => enlarge_eq hr _ x)

theorem place_whole {d : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (v : Point 2) (h : ℝ) :
    Whole (intensity d (place v r h)) := (whole hd hr (base_round h)).move (r • v)

theorem place_smooth (v : Point 2) (r h : ℝ) : ContDiff ℝ 1 (place v r h) :=
  ((Optics.smooth (base_round h)).comp
    ((contDiff_const.add contDiff_id).const_smul r⁻¹)).add contDiff_const

theorem transfer_test {D : Point 2 → ℝ} (hd : SmoothTest D) (v : Point 2) (r : ℝ) :
    SmoothTest (transfer v r D) := by
  obtain ⟨B,hB⟩ := hd.2
  exact ⟨hd.1.comp ((contDiff_const.add contDiff_id).const_smul r⁻¹),B,fun x => hB _⟩

theorem transfer_eq (hr : 0 < r) (D : Point 2 → ℝ) (v x : Point 2) :
    transfer v r D (r • (x-v)) = D x := by
  rw [transfer,smul_sub,add_sub_cancel,inv_smul_smul₀ hr.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
