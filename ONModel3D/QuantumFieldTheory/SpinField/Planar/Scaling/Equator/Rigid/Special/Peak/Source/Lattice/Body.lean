module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Probe
import Mathlib.Tactic.Ring

/-! Write the exact lattice sample as an iterated integral against
constant cell density. All three variables are jointly measurable
even where the transported sensor crosses its missing pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut cut_smooth cut_compact)
open Diagonal (active_radius)

def body (F : Frame) (w : Window) (a t s ε n h : ℝ) (v : Coordinates) :=
  outer t s n v.1.2 v.1.1 *
    (entry F w t s ε h v.1.2 v.1.1 (siteAt F v.2) / a^2)

def continuum (P : LengthPair) (t s ε n h : ℝ) (v : Coordinates) :=
  outer t s n v.1.2 v.1.1 * ideal P t s ε h v.1.2 v.1.1 v.2

variable {s h n : ℝ} {F : Frame} {w : Window}

theorem outer_measurable (t s n : ℝ) :
    Measurable (fun v : Angles => outer t s n v.2 v.1) := by
  have hm := (Cap.window_smooth n).continuous.measurable
  simp only [outer, atPoint, Motion.J, probeFactor, Motion.multiplier, chartScale, shiftTime, D, Q,
    Motion.denominator, quadratic_dot, dotProduct]
  fun_prop

theorem coefficient_measurable (w : Window) (t s ε : ℝ) (y : Point 2) :
    Measurable (fun v : Angles => coefficient w t s ε v.2 v.1 y) := by
  have hm := smoothTransition.continuous.measurable
  simp only [coefficient, movingGate, lengthLog, U, b, D, Q, quadratic_dot, dotProduct]
  fun_prop

theorem measured_entry (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < s)
    (H : WindowBound n) (hh : 0 < h) (hd : h ≤ H.δ) (t ε : ℝ) (z : Site) :
    Measurable (fun v : Angles =>
      outer t s n v.2 v.1 * coefficient w t s ε v.2 v.1 (F.position z) *
        drive F w t s h v.2 v.1 z) := by
  let G (v : Angles) := outer t s n v.2 v.1 * coefficient w t s ε v.2 v.1 (F.position z)
  have hG : Measurable G :=
    (outer_measurable t s n).mul (coefficient_measurable w t s ε (F.position z))
  have hL : Measurable (Function.uncurry (fun v : Angles => lengthLog t s v.2 v.1)) :=
    length_measurable t s
  have hV : Measurable (Function.uncurry (fun v : Angles => direction t s h v.2 v.1)) :=
    direction_measurable t s h
  unfold drive
  refine joint_response hν hρ hA (cut_smooth w.f).continuous (cut_compact hf)
    hG hL hV ?_ w.u w.v z
  intro v hv
  have hp : Cap.window n (atPoint s v.2) ≠ 0 :=
    fun he => hv (by simp only [G, outer, he, zero_mul])
  exact ⟨(length_smooth t hs.le v.2 v.1).continuous,
    (direction_smooth t s v.2 v.1 hh (hd.trans (active_radius H hp).1)).continuous⟩

theorem body_measurable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f) (hs : 0 < s)
    (H : WindowBound n) (hh : 0 < h) (hd : h ≤ H.δ) (a t ε : ℝ) :
    Measurable (body F w a t s ε n h) := by
  let Y (v : Angles × Site) := outer t s n v.1.2 v.1.1 *
    (entry F w t s ε h v.1.2 v.1.1 v.2 / a^2)
  have he : Measurable Y := by
    refine measurable_from_prod_countable_left fun z => ?_
    have hv := measured_entry hν hρ hA hf hs H hh hd t ε z
    simp only [Y, entry, ← mul_div_assoc, ← mul_assoc]
    exact hv.div_const _
  have hm : Measurable (fun v : Coordinates => (v.1, siteAt F v.2)) :=
    measurable_fst.prodMk ((site_measurable F).comp measurable_snd)
  change Measurable (Y ∘ (fun v : Coordinates => (v.1, siteAt F v.2)))
  exact he.comp hm

theorem sample_body (hw : 0 < w.L) (F : Frame) (a t s ε n h : ℝ) :
    sample F w a t s ε n h =
      ∫ u, ∫ x, ∫ y, body F w a t s ε n h ((u, x), y)
        ∂volume ∂volume ∂volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [sample_eq]
  simp only [body, integral_const_mul, integral_div, (moment_cell (F := F) hw t s ε h _ _).2]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
