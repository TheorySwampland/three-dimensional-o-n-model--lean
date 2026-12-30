module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Projection.Prediction
import Mathlib.Tactic.Linarith

/-! At fixed radii the four estimates used by the trial share a
single error parameter. The full outer volume bounds every index
set used in the finite sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Network.Eliminate.Origin.Point.Trim (clip)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

def countBox (R : ℕ) : ℝ := (box R).card

theorem countBox_one (R : ℕ) : 1 ≤ countBox R := by
  have h : 0 < (box R).card := card_pos.mpr ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
  unfold countBox
  exact_mod_cast (show 1 ≤ (box R).card from h)

theorem countBox_le {n R : ℕ} (hn : n ≤ R) : ((box n).card:ℝ) ≤ countBox R :=
  Nat.cast_le.mpr (card_le_card (Critical.Cut.box_subset hn))

def costBound (R : ℕ) (a : ℝ) : ℝ := 16 * countBox R * a

def sumBound (R : ℕ) (M : ℝ) : ℝ := countBox R * M

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

/-- The site estimates and margins needed to evaluate a trial. -/
structure Setting (h : Reported ν p P κ δ) (ℓ m r n R u t : ℕ) (a M : ℝ) : Prop where
  state : IsFreeBoundaryState betaChi ν
  homogeneous : Homogeneous p
  large : 64 ≤ ℓ
  wide : 64*ℓ^4 ≤ m
  core : r+2*m ≤ u
  middle : u+2*ℓ ≤ n
  room : n+m ≤ R
  scale : 16 ≤ t
  short : 2*t ≤ ℓ
  nonneg : 0 ≤ a
  threshold : 1 ≤ M
  accurate : Accurate ν p P u t n R a
  truncates : Truncates ν p P t n R a
  predicted : Predicted ν p P (Tier.layers h) ℓ n R a
  fourth : Fourth ν p P ℓ n R (a*M^3)

namespace Setting

variable {h : Reported ν p P κ δ} {a M : ℝ} (s : Setting h ℓ m r n R u t a M)

include s

theorem capacity : 3*ℓ+(t+1)^3*t ≤ m :=
  cone_size ((by norm_num : 1 ≤ 64).trans s.large) (by have := s.short; omega) s.wide

theorem width : 3*ℓ ≤ m := (Nat.le_add_right _ _).trans s.capacity

theorem inner : r+t ≤ u := by
  have := s.short
  have := s.core
  have := s.width
  omega

theorem buffer : u+(ℓ+1+7) ≤ n := by
  have := s.middle
  have := s.large
  omega

theorem packed : n+3*ℓ ≤ R := (Nat.add_le_add_left s.width n).trans s.room

theorem upper : u ≤ n := (Nat.le_add_right _ _).trans s.middle

theorem outside : n ≤ R := (Nat.le_add_right _ _).trans s.room

theorem full : u ≤ R := s.upper.trans s.outside

theorem window (hi : i ∈ box n) : StatisticalMechanics.move i (box m) ⊆ box R :=
  window_box hi s.room

theorem interior : 1 ≤ t := (by norm_num : 1 ≤ 16).trans s.scale

theorem one : 1 ≤ sumBound R M :=
  one_le_mul_of_one_le_of_one_le (countBox_one R) s.threshold

theorem cost_nonneg : 0 ≤ costBound R a :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (countBox_one R))) s.nonneg

theorem draw_probability (x z : Word A R) : IsProbabilityMeasure (draw ν p P u t x z) :=
  draw_prob s.state h s.full t x z

theorem average_calibration :
    (∑ x, entries p (box R) x * drawLoss ν p P u t x) ≤ 2 * (countBox R * a) :=
  (calibration s.state h s.upper s.outside s.accurate).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (countBox_le s.full) s.nonneg) zero_le_two)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
