module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Calibration.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small support after an arbitrary planar conditioning and a third noisy report. The report unit X need only satisfy a precision inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open Finset Real MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Bridge Equator.Window.Bridge.Overlap
open Equator.Window.Ramp (Panel truth)
open Recovery.Relay.Touch (thinCost thinCost_pos thinPower kernel_thin)
open Detect.Window.Bridge.Overlap (tax)
open Equator.Window.Ramp.White (labels)
open Equator.Arm.Opening.Guard (Flat)

variable {β : Length.Band} {G : ℕ → ℝ} {X H : ℝ} {C D ν M δ : ℝ}
    {r : ℕ} {c : Site} {J Λ : Finset Site} {A B T : Panel}

def reportCost (C D ν M : ℝ) :=
  2 * pairCost C ν (tax*(6*M*D^2)) * D^4 * M^2 * thinCost ν

theorem reportCost_pos (hD : 1 ≤ D) (hg : Equator.Window.Prediction.Profile G C ν) (hM : 0 < M) :
    0 < reportCost C D ν M := by
  have hD := zero_lt_one.trans_le hD
  have hp := pairCost_pos hg.one ν (tax*(6*M*D^2))
  have ht := thinCost_pos hg.lower hg.upper
  unfold reportCost
  positivity

set_option maxHeartbeats 620000 in
theorem finite (hD : 1 ≤ D) (hg : Equator.Window.Prediction.Profile G C ν)
    (ho : ∀ t, Dose.arm β (box t) 0 ≤ G t)
    (hG : ∀ t ≤ r, G t = D * Equator.Window.Prediction.magnetic (XY.freeState β) t)
    (hX : 0 < X) (hH : 0 ≤ H) (hScale : H/X ≤ M/boxSum (XY.freeState β) r)
    (hM : 0 < M) (hr : 1 ≤ r)
    (hJ : Flat J) (hs : J ⊆ Λ) (hv : move c (box (20*r)) ⊆ Λ)
    (ha : A.Fits (move c (box (7*r))) H) (hb : B.Fits (move c (box (7*r))) H)
    (ht : T.Fits (move c (box (7*r))) H)
    (hta : Disjoint (tags T) (tags A)) (htb : Disjoint (tags T) (tags B))
    (hab : Disjoint (tags A) (tags B)) (hδ : 0 ≤ δ) (hB : (B.support.card:ℝ) ≤ δ*(r:ℝ)^3) :
    excess (XY.freeLaw β Λ) X A.read (truth J ∪ T.read) B.read ≤
      reportCost C D ν M * δ ^ thinPower ν := by
  have hν := Detect.Row.of_band β
  let _ : Detect.Coupling β.val := ⟨hν.pos,hν.le⟩
  have hz := hν.boxSum_pos r
  have hc : move c (box (7*r)) ⊆ Λ := fun _ h =>
    hv (in_cube.mpr ((in_cube.mp h).trans (by exact_mod_cast (show 7*r ≤ 20*r by omega))))
  let A' := panel A X (ha.1.trans hc)
  let B' := panel B X (hb.1.trans hc)
  let T' := panel T X (ht.1.trans hc)
  let Z := 2*(M/boxSum (XY.freeState β) r)
  let P := pairCost C ν (tax*(6*M*D^2)) * D^4 * (boxSum (XY.freeState β) r / (r:ℝ)^3)^2
  have hP : 0 ≤ P := by
    have := pairCost_pos hg.one ν (tax*(6*M*D^2))
    unfold P
    positivity
  have hpA (x : ↥Λ) : A'.price x ≤ Z :=
    (panel_price A _ _ hX hH ha x).trans (mul_le_mul_of_nonneg_left hScale zero_le_two)
  have hpB (x : ↥Λ) : B'.price x ≤ Z :=
    (panel_price B _ _ hX hH hb x).trans (mul_le_mul_of_nonneg_left hScale zero_le_two)
  have hpT (x : ↥Λ) : T'.price x ≤ Z :=
    (panel_price T _ _ hX hH ht x).trans (mul_le_mul_of_nonneg_left hScale zero_le_two)
  have he := (Layout.of_panel T X (ht.1.trans hc)).excess_eq
    (Layout.of_panel A X (ha.1.trans hc))
    (Layout.of_panel B X (hb.1.trans hc)) XY.aligned hν.pos.le hs hta htb hab
  rw [labels,tags_read,tags_read,tags_read] at he
  change _ = T'.info A' B' _ _ at he
  rw [XY.freeLaw,he]
  have hI : T'.info A' B' (freeGraph hν.pos.le Λ) (observedSites Λ J) ≤
      P * (Z^2 * ∑ x ∈ A.support, ∑ y ∈ B.support, kernel ν r J x y) / 2 := by
    refine T'.info_le A' B' _ _ (fun h hh k hk => ?_)
    have hp (x : ↥Λ) : (T'.join (A'.line B' h k)).price x ≤ 6*M / boxSum (XY.freeState β) r :=
      (General.price T' A' B' hpT hpA hpB hh hk x).trans_eq (by unfold Z; ring)
    refine Guard.Hole.split_total (β := β.val) (S := J) T' A' B'
      (ha.1.trans hc) (hb.1.trans hc) (fun i => i.1.property) (fun i => i.1.property)
      hpA hpB (by unfold Z; positivity) hP (kernel_nonneg ν r J) fun i j => ?_
    refine (Detect.Window.Bridge.Overlap.normalized ⟨hν.pos.le,hν.le⟩ hν hD hg hG (fun t _ => ho t) (by positivity : 0 < 6*M)
      hr hv (T'.join (A'.line B' h k))
      (General.nonneg T' A' B' h k (fun i => panel_nonneg T _ _ i)
        (fun i => panel_nonneg A _ _ i) (fun i => panel_nonneg B _ _ i))
      hp (A'.color i) (B'.color j) (A'.atSite i) (B'.atSite j)
      (ha.1 i.1.property) (hb.1 j.1.property)).trans_eq ?_
    unfold P
    ring
  have hthin := kernel_thin hr hg.lower hg.upper hJ ha.1 hb.1 hδ hB
  refine (hI.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hthin (sq_nonneg Z)) hP)
    zero_le_two)).trans_eq ?_
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  unfold P Z reportCost
  field_simp [hz.ne',hr'.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
end
