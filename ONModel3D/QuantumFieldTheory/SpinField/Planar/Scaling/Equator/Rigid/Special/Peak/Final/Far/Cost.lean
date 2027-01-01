module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Quote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb a variable correction and two sensor prices before choosing the physical visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

theorem analytic (hε : ε ≤ 1/1000) (C A : ℝ) :
    ∀ᶠ R in atTop, 8*cutCost R ε A*cutCost R ε A*C^2 ≤ R^(1+14*A) := by
  let p := 2*ε+(-A)*(-7)
  filter_upwards [absorb (show p+p < 1+14*A by unfold p; linarith only [hε]) (8*C^2),
    eventually_gt_atTop (0:ℝ)] with R hR hp
  have he : cutCost R ε A = R^p := by
    rw [cutCost,nominal,← rpow_mul hp.le,← rpow_add hp]
  rw [rpow_add hp] at hR
  rw [he]
  exact (le_of_eq (by ring)).trans hR

theorem residual (hε : ε ≤ 1/1000) (N C : ℝ) :
    ∀ᶠ R in atTop,
      (N*error R*nominal R ε + N*(error R+nominal R ε)*error R)*C^2 ≤ R^(-(20:ℝ)) := by
  filter_upwards [add_bounds (show -(26:ℝ)+2*ε < -20 by linarith only [hε])
    (show -(26:ℝ)+ -26 < -20 by norm_num) (2*N*C^2) (N*C^2),
    eventually_gt_atTop (0:ℝ)] with R hR hp
  rw [rpow_add hp,rpow_add hp] at hR
  unfold error nominal
  exact (le_of_eq (by ring)).trans hR

theorem both (hε : 0 < ε) (N C : ℝ) :
    ∀ᶠ R in atTop, N*nominal R ε*nominal R ε*C^2 ≤ R^(3*(10*ε)) := by
  filter_upwards [absorb (show 2*ε+2*ε < 3*(10*ε) by linarith only [hε]) (N*C^2),
    eventually_gt_atTop (0:ℝ)] with R hR hp
  rw [rpow_add hp] at hR
  unfold nominal
  exact (le_of_eq (by ring)).trans hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
