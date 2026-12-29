module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Equality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two Gaussian tables are read in the same conditional law.
The finite information identity sums the conditional covariance over
the actual supports, with the third noisy table already observed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch

open Finset Real MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Bridge Equator.Window.Bridge.Overlap
open Equator.Window.Ramp (Panel truth)
open Equator.Window.Ramp.White (labels)
open Equator.Arm.Opening.Guard (Flat)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D ν M δ : ℝ}
    {r : ℕ} {c : Site} {J Λ : Finset Site} {A B T : Panel}

def reportCost (C D ν M : ℝ) :=
  2 * pairCost C ν (6*M*D^2) * D^4 * M^2 * thinCost ν

theorem reportCost_pos (a : Calibration μ D C ν) (hM : 0 < M) :
    0 < reportCost C D ν M := by
  have hD := zero_lt_one.trans_le a.one
  have hp := pairCost_pos a.profile.one ν (6*M*D^2)
  have ht := thinCost_pos a.profile.lower a.profile.upper
  unfold reportCost
  positivity

theorem finite (a : Calibration μ D C ν) (hM : 0 < M) (hr : 1 ≤ r)
    (hJ : Flat J) (hs : J ⊆ Λ) (hv : move c (box (20*r)) ⊆ Λ)
    (ha : A.Fits (move c (box (7*r))) M) (hb : B.Fits (move c (box (7*r))) M)
    (ht : T.Fits (move c (box (7*r))) M)
    (hta : Disjoint (tags T) (tags A)) (htb : Disjoint (tags T) (tags B))
    (hab : Disjoint (tags A) (tags B)) (hδ : 0 ≤ δ) (hB : (B.support.card:ℝ) ≤ δ*(r:ℝ)^3) :
    excess (XY.freeLaw betaChi Λ) (boxSum μ r) A.read (truth J ∪ T.read) B.read ≤
      reportCost C D ν M * δ ^ thinPower ν := by
  have hz := boxSum_pos a.free r
  have hc : move c (box (7*r)) ⊆ Λ := fun _ h =>
    hv (in_cube.mpr ((in_cube.mp h).trans (by exact_mod_cast (show 7*r ≤ 20*r by omega))))
  let A' := panel A (boxSum μ r) (ha.1.trans hc)
  let B' := panel B (boxSum μ r) (hb.1.trans hc)
  let T' := panel T (boxSum μ r) (ht.1.trans hc)
  let Z := 2*(M/boxSum μ r)
  let P := pairCost C ν (6*M*D^2) * D^4 * (boxSum μ r / (r:ℝ)^3)^2
  have hP : 0 ≤ P := by
    have := pairCost_pos a.profile.one ν (6*M*D^2)
    unfold P
    positivity
  have hpA (x : ↥Λ) : A'.price x ≤ Z := panel_price A _ _ hz hM.le ha x
  have hpB (x : ↥Λ) : B'.price x ≤ Z := panel_price B _ _ hz hM.le hb x
  have hpT (x : ↥Λ) : T'.price x ≤ Z := panel_price T _ _ hz hM.le ht x
  have he := (Layout.of_panel T (boxSum μ r) (ht.1.trans hc)).excess_eq
    (Layout.of_panel A (boxSum μ r) (ha.1.trans hc))
    (Layout.of_panel B (boxSum μ r) (hb.1.trans hc)) XY.aligned betaChi_pos.le hs hta htb hab
  rw [labels,tags_read,tags_read,tags_read] at he
  change _ = T'.info A' B' _ _ at he
  rw [XY.freeLaw,he]
  have hI : T'.info A' B' (freeGraph betaChi_pos.le Λ) (observedSites Λ J) ≤
      P * (Z^2 * ∑ x ∈ A.support, ∑ y ∈ B.support, kernel ν r J x y) / 2 := by
    refine T'.info_le A' B' _ _ (fun h hh k hk => ?_)
    have hp (x : ↥Λ) : (T'.join (A'.line B' h k)).price x ≤ 6*M / boxSum μ r :=
      (General.price T' A' B' hpT hpA hpB hh hk x).trans_eq (by unfold Z; ring)
    refine Equator.Arm.Opening.Guard.Hole.split_total T' A' B'
      (ha.1.trans hc) (hb.1.trans hc) (fun i => i.1.property) (fun i => i.1.property)
      hpA hpB (by unfold Z; positivity) hP (kernel_nonneg ν r J) fun i j => ?_
    refine (normalized a.free a.one a.profile a.upper (by positivity : 0 < 6*M)
      hr hv (T'.join (A'.line B' h k))
      (General.nonneg T' A' B' h k (fun i => panel_nonneg T _ _ i)
        (fun i => panel_nonneg A _ _ i) (fun i => panel_nonneg B _ _ i))
      hp (A'.color i) (B'.color j) (A'.atSite i) (B'.atSite j)
      (ha.1 i.1.property) (hb.1 j.1.property)).trans_eq ?_
    unfold P
    ring
  have hthin := kernel_thin hr a.profile.lower a.profile.upper hJ ha.1 hb.1 hδ hB
  refine (hI.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hthin (sq_nonneg Z)) hP)
    zero_le_two)).trans_eq ?_
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  unfold P Z reportCost
  field_simp [hz.ne',hr'.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
end
