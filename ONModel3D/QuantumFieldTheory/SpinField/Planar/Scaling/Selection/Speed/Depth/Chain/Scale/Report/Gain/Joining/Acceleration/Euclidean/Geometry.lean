module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The period, microscopic chart and collar determine a
fixed registration range and a delay. Only the final size
constraint refers to the large block width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

structure Range (u r H δ : ℝ) : Prop where
  pos : 0 < r
  width : r ≤ 1/6
  slack : 0 < δ
  thin : δ ≤ 1/10
  large : 6 ≤ H
  margin : 2*u ≤ r*H

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem scales (F : Frame κ) :
    ∀ᶠ w in atTop, (scale F w).val ≤ 1/6 := by
  have ht := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ F.period_gt F.long_pos))
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/6)] with w hw
  exact (Slot.scale_val _ _).le.trans hw

theorem ranges (u : ℝ) (hr : 0 < r) (hr' : r ≤ 1/6) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    ∀ᶠ H in atTop, Range u r H δ := by
  filter_upwards [eventually_ge_atTop 6,eventually_ge_atTop (2*u/r)] with H hH h
  exact ⟨hr,hr',hδ,ht,hH,(div_le_iff₀ hr).mp h |>.trans_eq (mul_comm _ _)⟩

variable (b : Range u r H δ)
include b

theorem delays : ∀ᶠ a in atTop, Collar X₀.F u r (r*δ/10) a := by
  apply Lag.collar
  · rw [abs_of_pos b.pos]
    exact b.width
  · exact div_pos (mul_pos b.pos b.slack) (by norm_num)
  have hu := mul_le_mul b.width b.thin b.slack.le (by norm_num)
  linarith only [hu,X₀.h.lower]

theorem schemes (hβ : X₀.F.period = width β) (z : Collar X₀.F u r (r*δ/10) a) :
    ∀ᶠ n in atTop, Cluster.Scheme X₀.F u r H δ (level X₀ β (a+n)) a := by
  have ht : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n a) tendsto_id
  have hh := (tendsto_pow_atTop_atTop_of_one_lt X₀.large).comp ht
  filter_upwards [hh.eventually_ge_atTop ((54*H+u/r)/δ),eventually_gt_atTop 0]
    with n hn hn'
  have hw := level_eq X₀ (n := a+n) hβ (by omega)
  refine ⟨⟨b.pos,by linarith only [X₀.h.lower],b.slack,b.thin,b.large,b.margin,?_⟩,
    ?_,z.narrow,X₀.h.fit.one,X₀.h.upper,?_⟩
  · rw [hw,mul_comm δ]
    exact (div_le_iff₀ b.slack).mp hn
  · exact ⟨-((X₀.F.long*(a+n):ℕ):ℤ),by rw [hw,← Slot.scale_val,Slot.scale_lattice]⟩
  have hu := mul_le_mul b.width (add_le_add_right b.thin (1/2)) (by linarith only [b.slack])
    (by norm_num)
  exact hu.trans (by linarith only [X₀.h.lower])


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
