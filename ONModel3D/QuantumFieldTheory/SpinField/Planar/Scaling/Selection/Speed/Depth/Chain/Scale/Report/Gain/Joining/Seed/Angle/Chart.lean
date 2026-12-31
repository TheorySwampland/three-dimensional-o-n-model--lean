module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Cone
import Mathlib.Tactic.Ring

/-! The local joint reading is the fine energy summed over all
daughters plus one report tilt. Its correction uses the fine
weighted update scores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)

structure Chart (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] (L m R u n t ℓ : ℕ) where
  ν : ProbabilityMeasure Ω
  p : Reference.Letters A
  P : Sensor A 0 L
  κ : ℝ
  δ : ℝ
  free : IsFreeBoundaryState betaChi ν
  reported : Reported ν p P κ δ
  μ : ProbabilityMeasure (Word A (combine R m) × Ω)
  exterior : Exterior ν P (combine R m) (combine u m)
  W : Site → Word A m → ℝ
  start : 1 ≤ t
  short : t ≤ ℓ
  large : 8 ≤ ℓ
  room : combine u m + (ℓ+1+7) ≤ combine n m
  full : combine n m + 3*ℓ ≤ combine R m

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

include c in
theorem upper : combine u m ≤ combine R m := by
  have := c.room
  have := c.full
  omega

include c in
theorem inner : u ≤ n := by
  have h := c.room
  have hu : u*Block.width m ≤ n*Block.width m := by unfold combine at h; omega
  exact Nat.le_of_mul_le_mul_right hu (Block.width_pos _)

include c in
theorem outer : n ≤ R := by
  have h := c.full
  have hu : n*Block.width m ≤ R*Block.width m := by unfold combine at h; omega
  exact Nat.le_of_mul_le_mul_right hu (Block.width_pos _)

def raw (i : Site) (x : Word (Word A m) R) (σ : Ω) : ℝ :=
  c.W i (Carrier.extend x i) +
    ∑ a : ↥(box m), rungAt c.ν c.P ℓ (child m i a) (flat x) σ

def correction (i : Site) (x : Word (Word A m) R) (σ : Ω) : ℝ :=
  ∑ a : ↥(box m), residual c.P c.μ.toMeasure (combine u m) t (combine n m) ℓ
    (child m i a) (flat x) σ

def left (M : ℝ) (i : Site) (x : Word (Word A m) R) (σ : Ω) := clip M (c.raw i x σ)

def gap (M : ℝ) (i : Site) (x : Word (Word A m) R) (σ : Ω) :=
  c.raw i x σ - c.left M i x σ - c.correction i x σ

def right (z : Word (Word A m) R) (σ : Ω) :=
  tilt c.W n z + fixedPart c.ν c.P c.μ.toMeasure (combine u m) t (combine n m) ℓ (flat z) σ

theorem raw_measurable (i : Site) (x : Word (Word A m) R) : Measurable (c.raw i x) := by
  obtain ⟨_,hb⟩ := rungAt_test (R := combine R m) c.reported ℓ
  exact measurable_const.add (Finset.measurable_fun_sum _ fun a _ => (hb (child m i a) (flat x)).1)

theorem left_test (hM : 0 ≤ M) (i : Site) (x : Word (Word A m) R) : Stress.Fixed.Gap.Report.Test (c.left M i x) M :=
  clip_test hM (c.raw_measurable i x)

theorem gap_measurable (hM : 0 ≤ M) (i : Site) (x : Word (Word A m) R) :
    Measurable (c.gap M i x) :=
  ((c.raw_measurable i x).sub (c.left_test hM i x).1).sub
    (Finset.measurable_fun_sum _ fun a _ =>
      residual_measurable c.reported c.μ.toMeasure _ _ _ _ (child m i a) (flat x))

theorem right_measurable (z : Word (Word A m) R) : Measurable (c.right z) :=
  measurable_const.add (fixedPart_measurable c.reported c.μ.toMeasure _ _ _ _ (flat z))

theorem left_sum (M : ℝ) (x : Word (Word A m) R) (σ : Ω) :
    (∑ i ∈ box n, c.left M i x σ) + (∑ i ∈ box n, c.gap M i x σ) =
      tilt c.W n x + ∑ j ∈ box (combine n m),
        adjusted c.ν c.P c.μ.toMeasure (combine u m) t (combine n m) ℓ j (flat x) σ := by
  rw [← grouped_sum]
  simp only [tilt,adjusted,gap,raw,correction,sum_sub_distrib,sum_add_distrib]
  ring

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
