module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Geometry.Zone
import Mathlib.Tactic.FinCases

/-! Orthogonal projection onto the exact lattice plane sends
each relay site near the plane into the prescribed finite ring.
The relay's distance from that ring excludes all such sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Critical Uniqueness StatisticalMechanics PhaseDiagram
open Recovery (location)
open QFTInfra.Foundation
open Metric (ball closedBall)
open Turn (center level localBoxAt local_iff center_distance box_small size_limit level_limit)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open scoped Classical Topology

namespace Region

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r v d : ℝ}
    {h : Realizes ν S p u Q} {n : ℕ} {x : Site}

def foot (a : ℕ) (x : Site) : Site := ![x 0,x 1,(a:ℤ)]

theorem foot_distance (b : Spacing) (a : ℕ) (x : Site) :
    b.val * ‖turn a x - turn a (foot a x)‖ = |b.val * a - location b x 2| := by
  have he : turn a x - turn a (foot a x) = Pi.single 0 ((a:ℤ) - x 2) := by
    funext i
    fin_cases i <;> simp [turn_apply,foot]
  rw [he,Pi.norm_single,Int.norm_eq_abs,Int.cast_sub,Int.cast_natCast,
    location,← mul_sub,abs_mul,abs_of_pos b.property]

theorem foot_band (hw : 0 < w) (ho : 5*w/2 < Turn.outsideRadius w s)
    (hl : 9*w/8 < dist (location (Window.mesh h n) x) (center t))
    (hr : dist (location (Window.mesh h n) x) (center t) < 49*w/20)
    (ha : |location (Window.mesh h n) x 2 - t| < w) :
    foot (level t u n) x ∈ Turn.bandAt h t w s n := by
  have hr' := hr.trans (by linarith : 49*w/20 < Turn.outsideRadius w s)
  refine ⟨Turn.mem_face.mpr ⟨rfl,(lateral hr').1,(lateral hr').2.1⟩,fun hx => ?_⟩
  have h₀ : |location (Window.mesh h n) x 0| < w := hx.2.1
  have h₁ : |location (Window.mesh h n) x 1| < w := hx.2.2
  apply hl.not_ge
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simpa [center] using h₀.le.trans (by linarith : w ≤ 9*w/8)
  · simpa [center] using h₁.le.trans (by linarith : w ≤ 9*w/8)
  simpa [center] using ha.le.trans (by linarith : w ≤ 9*w/8)

theorem away {c : ℝ} (hc : 0 < c)
    (hw : 0 < w) (ho : 5*w/2 < Turn.outsideRadius w s)
    (hd : 2*d ≤ w) (hd' : 3*d ≤ c*w)
    (hr : w < (Window.mesh h n).val * relay u w n)
    (ht : |(Window.mesh h n).val * level t u n - t| < d)
    (hl : 9*w/8 < dist (location (Window.mesh h n) x) (center t))
    (hu : dist (location (Window.mesh h n) x) (center t) < 49*w/20)
    (hp : ∀ y ∈ Turn.bandAt h t w s n,
      c * relay u w n ≤ ‖turn (level t u n) x - turn (level t u n) y‖) :
    2*d ≤ |location (Window.mesh h n) x 2 - t| := by
  refine le_of_not_gt fun he => ?_
  have hx := foot_band hw ho hl hu (he.trans_le hd)
  have h₁ := mul_le_mul_of_nonneg_left (hp _ hx) (Window.mesh h n).property.le
  rw [foot_distance,mul_left_comm] at h₁
  have h₂ := mul_lt_mul_of_pos_left hr hc
  have h₃ := abs_sub_le ((Window.mesh h n).val * level t u n) t (location (Window.mesh h n) x 2)
  rw [abs_sub_comm t] at h₃
  linarith only [ht,he,h₁,h₂,h₃,hd']

theorem double_box (h : Realizes ν S p u Q) (hw : 0 < w) (ht : 0 < t) :
    ∀ᶠ n in atTop, (localBoxAt (level t u n) (2*relay u w n) : Set Site) ⊆
      Collar.table h (ball (center t) (49*w/20)) n := by
  have hz : Tendsto (fun n => (Window.mesh h n).val * ((2*relay u w n : ℕ):ℝ))
      atTop (𝓝 (2*(6*w/5))) := by
    refine ((size_limit h (by positivity : 0 ≤ 6*w/5)).const_mul 2).congr fun n => ?_
    simp only [Nat.cast_mul,Nat.cast_ofNat,relay,span,mul_left_comm]
  exact box_small h ht hz (by linarith)

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
