module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Sensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Cut the spatial sum at a fixed radius, using the radial window only for the inner sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}

def sensorCut (F : Frame) (w : Window) (i : Fin 3) (J Y : Site → ℝ) (z : Site) :=
  if coefficient F w.a w.L i z = 0 then 0 else J z*Y z

theorem cap (ha : 0 < w.a) (hl : 0 < w.L) :
    F.RadialWindow (F.extent w.L) w.a reach (Near.cap F w reach (fun _ => 1)) := by
  have h := Frame.radial_cut F ha hl le_rfl
  constructor
  · intro z hz
    unfold Near.cap at hz
    split at hz
    · rename_i he
      have hu := h.support z (right_ne_zero_of_mul hz)
      exact ⟨hu.1,hu.2.1,he⟩
    contradiction
  · intro z
    unfold Near.cap
    split
    · rw [one_mul]; exact h.bound z
    simp
  intro p b z
  unfold Near.cap
  rw [F.position_sites]
  split
  · rw [h.cubic p b z]
  rfl

theorem split (F : Frame) (w : Window) (J Y : Site → ℝ) (i : Fin 3) :
    (∑ z ∈ box (F.extent w.L), record F w J Y i z) =
    (∑ z ∈ box (F.extent w.L), F.ringMoment (Near.cap F w reach (fun _ => 1)) i z *
      sensorCut F w i J Y z) +
    ∑ z ∈ (box (F.extent w.L)).filter (fun z => reach < ‖F.position z‖), record F w J Y i z := by
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Near.ring,sensorCut,record]
  by_cases h : ‖F.position z‖ ≤ reach
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h)]
    split
    · rename_i he
      rw [he]
      ring
    ring
  rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h)]
  ring

theorem active {z : Site} (ha : 0 < w.a) (hl : 0 < w.L)
    (h : coefficient F w.a w.L i z ≠ 0) :
    w.a < ‖F.position z‖ ∧ ‖F.position z‖ < 4*w.L :=
  Trim.space (d := -1) (R := ‖F.position z‖)
    ⟨h,by linarith only [norm_nonneg (F.position z)],le_rfl⟩ ha hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
