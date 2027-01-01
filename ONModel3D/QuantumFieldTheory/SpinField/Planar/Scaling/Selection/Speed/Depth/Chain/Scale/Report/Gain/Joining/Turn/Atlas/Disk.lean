module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Word
import Mathlib.Tactic.Positivity

/-! A common holomorphic disk for every measured finite tilt and its stopped versions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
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

open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

namespace Atlas

variable {X₀ z g o hp curve}

variable (F₀ : Atlas X₀ z g o hp curve M P D) {t : ℝ}

open Reference Reflect.Readout Translation Metric
variable [MeasurableSpace A]


theorem common_disk :
    ∃ δ R, ∀ (base : Letters (Word A m)) (zone : Finset Site) (i : Inputs o) (m₀ : ℕ → Bool),
      (F₀.trial base zone i m₀).Disk δ R := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  obtain ⟨δ,hδ,hs,hp'⟩ := small_disk (max T 0 * Acceleration.price (P+1) F₀.cost) F₀.branch.positive
  exact ⟨δ,_,fun base zone i =>
    (F₀.observation base zone i).disk (le_max_right T 0) hδ hs hp'⟩

theorem real_positive (ht : F₀.Controlled t) (base : Letters (Word A m))
    (zone : Finset Site) (i : Inputs o) (m₀ : ℕ → Bool) (x : Site) (w : Word A m) :
    1/2 ≤ (1 + (F₀.trial base zone i m₀).u x w t).re ∧
      ((F₀.trial base zone i m₀).u x w t).im = 0 := by
  by_cases hx : x ∈ zone
  · rw [F₀.trial_weight ht base hx i m₀ w,F₀.trial_real ht base hx i m₀ w,
      Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨ht.2 m₀ i x w,rfl⟩
  rw [(F₀.trial base zone i m₀).off x hx w t]
  norm_num

theorem tail_bound (base : Letters (Word A m)) (zone : Finset Site) (i : Inputs o)
    (N : ℕ) (x : Site) (w : Word A m) {t : ℂ} (ht : t ∈ Metric.ball 0 F₀.disk) :
    ‖(F₀.trial base zone i (stop N)).u x w t - (F₀.trial base zone i full).u x w t‖ ≤
      2*max T 0*Acceleration.price (P+1) F₀.cost*(1/2)^N := by
  let W := F₀.observation base zone i
  have hp' := Acceleration.price_pos (P+1) F₀.branch.curve.path.patch.cost
  exact (F₀.branch.curve.path.tilt_error (W.read x w) ht N).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (W.bound x w) zero_le_two) hp'.le) (by positivity))

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
