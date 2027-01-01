module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Scale.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Scale.Inner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one constant for the magnetic charge, the error in replacing
the scalar by its mask and the final separated covariance. -/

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

open Source.Tail.Band (Allow)
open Source.Tail.Remove (Watch Observer)
open Source.Tail.Outer (hole)
variable {V N R n η : ℝ}

variable {k φ : ℝ} {m : Endpoint.Mode}
open Source.Insertion (cov)
open Source.Tail.Outer (Estimate)

open Moment.Scale (signal thin outer inner)
variable {T E C : ℝ}

def residual (S : Shell ν A G) (b U H δ : ℝ) := S.D * bound S b H * totalCost S b U δ

def direct (S : Shell ν A G) (b H : ℝ) := S.D*bound S b H*S.P.A

def weight (S : Shell ν A G) (b H : ℝ) := S.D*bound S b H*point S b

def combined (S : Shell ν A G) (b U H δ T L : ℝ) :=
  let Z := bound S b H
  let A := residual S b U H δ
  let B := 2*L*Z*U
  let C := weight S b H
  let D := S.D*Z^2*T^3
  let E := direct S b H
  max 1 (max (|A|+|B|+|E|) (max (2*|C|) |D|))

structure Budget (S : Shell ν A G) (b U H δ T L C : ℝ) : Prop where
  high : 1 ≤ C
  large : |residual S b U H δ|+|2*L*bound S b H*U| ≤ C
  plain : |residual S b U H δ|+|direct S b H| ≤ C
  magnetic : 2*|weight S b H| ≤ C
  initial : |S.D*bound S b H^2*T^3| ≤ C

theorem budget (S : Shell ν A G) (b U H δ T L : ℝ) :
    Budget S b U H δ T L (combined S b U H δ T L) := by
  unfold combined
  refine ⟨le_max_left ..,?_,?_,?_,?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact (add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl).trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
