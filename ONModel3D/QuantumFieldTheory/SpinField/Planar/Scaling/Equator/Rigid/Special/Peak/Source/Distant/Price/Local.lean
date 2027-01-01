module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common fixed charge covers the two types of insertion. Only
the unit-aperture calibration bound depends on the outer position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

open Equator.Quiet.Profile.Price (Paid)

open Source.Expansion (counter counter_nonneg counter_le)
open Source.Tail.Remove (Charged)
open Moment.Endpoint (sensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {S : Shell F.ν A G} {q p D l b r d H U X : ℝ} {z : Site}

def loss (S : Shell ν A G) (b H : ℝ) :=
  Source.Cloud.fullCost S.P S.T G.cost S.K H S.σ (S.T.margin*b)
    (counter S.T G.cost 1 * b^(-(1:ℝ)))

def point (S : Shell ν A G) (b : ℝ) :=
  S.P.magnetic * (S.T.margin*b)^(-(3/4:ℝ))

def bound (S : Shell ν A G) (b H : ℝ) :=
  max 1 (max (A*point S b) (loss S b H))

theorem bound_one (S : Shell ν A G) (b H : ℝ) : 1 ≤ bound S b H := le_max_left ..

theorem loss_le (S : Shell ν A G) (hb : 0 < b) (hU : 1 ≤ U) :
    Source.Cloud.fullCost S.P S.T G.cost S.K H S.σ (S.T.margin*b)
        (counter S.T G.cost U * b^(-(1:ℝ))) ≤ bound S b H * U := by
  have hu := zero_le_one.trans hU
  have hd : 0 < S.T.margin*b := by linarith only [S.T.margin_mul hb.le,hb]
  have hc : counter S.T G.cost U ≤ counter S.T G.cost 1 * U := by
    have h₀ := counter_nonneg S.T G.cost 0
    unfold counter at h₀ ⊢
    rw [abs_of_nonneg hu,abs_one]
    rw [abs_zero,add_zero] at h₀
    linarith only [le_mul_of_one_le_right h₀ hU]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show loss S b H ≤ bound S b H from (le_max_right ..).trans (le_max_right ..)) hu)
  unfold loss Source.Cloud.fullCost
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right
    (mul_nonneg (abs_nonneg _) (by unfold Source.Cloud.wall; positivity)) hU) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ b^(-(1:ℝ)))) (abs_nonneg _)) (by positivity)) ?_
  exact le_of_eq (by ring)

structure Local (F : Frame) {A : ℝ} {G : Primitive.Control} (S : Shell F.ν A G)
    (a q X l b : ℝ) : Prop where
  slice : Source.Cloud.Slice F G.cost a q X l
  ready : F.Ready S.P l
  slow : q ≤ S.σ/2
  opening : Opening S b

namespace Local

variable (h : Local F S a q X l b)
include h

theorem positive : 0 < b := h.opening.unit.1

theorem margin : b ≤ S.T.margin*b := by
  linarith only [S.T.margin_mul h.positive.le,h.positive]

theorem price (hf : PositiveSource f A) (hu : t ∈ Icc l b) (hH : 0 ≤ H)
    (hh : Source.Cloud.Regular f (F.position z) S.σ H b)
    (hU : 1 ≤ U) (hc : |F.correction 1 z ω| ≤ U*a) (flag : Bool) :
    Paid (F.region z (1/10^9)) (F.site f)
      (sensor F a t z ω flag f) (bound S b H * U) := by
  have hd : 8*(S.T.margin*b) ≤ 1 := by linarith only [h.opening.inner]
  have hb := hu.1.trans hu.2
  refine Paid.extend ?_ (F.region_mono z h.opening.inner)
  cases flag
  · have h₀ := h.ready
    have hp : Source.Cloud.Prepared S.P F l :=
      ⟨rfl,h₀.time,h₀.smooth,h₀.fine,h₀.room,h₀.small⟩
    have hm : |F.correction 1 z ω/a| ≤ U := by
      rwa [abs_div,abs_of_pos h.slice.size,div_le_iff₀ h.slice.size]
    have he := counter_le h.slice hm ⟨hb,le_rfl⟩ h.opening.unit.2 S.T
    exact (h.slice.leg hp h.opening.unit.2 rfl hd S.holder h.slow S.edge S.edge_pos
      hf hH hh he hu).1.mono (loss_le S h.positive hU)
  change Paid _ _ (f (F.position z) • F.point (F.position z)) _
  have ht := (h.ready.extend (hb.trans h.margin) hd).paid_magnetic hf z
  refine (ht.smul _).mono ?_
  rw [abs_of_nonneg (hf.range _).1]
  exact (mul_le_mul_of_nonneg_right (hf.range _).2 ht.nonneg).trans
    (((le_max_left ..).trans (le_max_right ..)).trans
      (le_mul_of_one_le_right (zero_le_one.trans (bound_one S b H)) hU))

end Local
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
