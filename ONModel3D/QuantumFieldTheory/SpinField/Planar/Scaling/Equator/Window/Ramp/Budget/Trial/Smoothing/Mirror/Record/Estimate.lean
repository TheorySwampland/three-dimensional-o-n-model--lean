module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Aggregate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

/-! The normalized records bound the sum of square roots of
covariances of all tests, independently of the size of the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}
variable {ι : Type} [Fintype ι] {X Y : ι → Observable}

/-- The cost is measured under the free marginal of the same large
volume in which the two local tests are evaluated. -/
def Paid (Ω : Finset Site) (s : Side) : Prop :=
  (∑ ω : BondState s.area, 4 ^ Tail.count s.window s.wall ω *
      ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Ω).toMeasure) ≤ 2

structure Admissible (s : Side) (X : ι → Observable) : Prop where
  continuous : ∀ i, Continuous (X i)
  localize : ∀ i, DependsOn (X i) (s.window : Set Site)
  even : ∀ i σ, X i (rotateConfig (XY.spinMul (-1)) σ) = X i σ
  bound : ∀ σ, ∑ i, |X i σ| ≤ 2

theorem Admissible.price (h : Admissible s X) (hs : Ready o s) (hm : Paid Ω s) :
    (∑ i, ∑ ω, ∫ a, Record.price o s (sample Ω (X i)) ω a ∂XY.product ↥Ω) ≤ 16 :=
  Single.budget hs hm (fun i => sample Ω (X i))
    (fun i => continuous_sample (h.continuous i)) (fun _ => h.bound _)

theorem Admissible.score (hX : Admissible s X) (hY : Admissible t Y)
    (hs : Ready o s) (ht : Ready o t) (hd : Remote o s t)
    {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ 1) (hr : Scale.Rotates s.area t.area Ω L)
    (i : ι) (ω : BondState s.area) (ξ : BondState t.area) (a b : Angles Ω) :
    |both o s t (sample Ω (X i)) (sample Ω (Y i)) ω ξ a b -
      value o s (sample Ω (X i)) ω a * value o t (sample Ω (Y i)) ξ b| ≤
      (11 * Real.exp 11) * L * Record.price o s (sample Ω (X i)) ω a *
        Record.price o t (sample Ω (Y i)) ξ b :=
  Score.bound Pattern.bound hs ht hd hl hl' hr
    (hs.reads (hX.localize i)) (Cube.even (hs.localize (hX.localize i)) (hX.even i))
    (ht.reads (hY.localize i)) (Cube.even (ht.localize (hY.localize i)) (hY.even i))
    ω ξ a b

theorem estimate (hs : Ready o s) (ht : Ready o t) (hd : Remote o s t)
    (hm : Paid Ω s) (hn : Paid Ω t) (hX : Admissible s X) (hY : Admissible t Y)
    {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ 1) (hr : Scale.Rotates s.area t.area Ω L) :
    let μ := (XY.freeLaw betaChi Ω).toMeasure
    (∑ i, Real.sqrt |(∫ σ, X i σ * Y i σ ∂μ) -
      (∫ σ, X i σ ∂μ) * (∫ σ, Y i σ ∂μ)|) ≤
        16 * Real.sqrt (11 * Real.exp 11) * Real.sqrt L := by
  have hF (i) := continuous_sample (Ω := Ω) (hX.continuous i)
  have hG (i) := continuous_sample (Ω := Ω) (hY.continuous i)
  have hc : 0 ≤ 11 * Real.exp 11 := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have h := Aggregate.bound (XY.product ↥Ω) hl hc
    (fun i => value o s (sample Ω (X i))) (fun i => price o s (sample Ω (X i)))
    (fun i => value o t (sample Ω (Y i))) (fun i => price o t (sample Ω (Y i)))
    (fun i => both o s t (sample Ω (X i)) (sample Ω (Y i)))
    (fun i => Score.continuous_value o s (hF i)) (fun i => Score.continuous_price o s (hF i))
    (fun i => Score.continuous_value o t (hG i)) (fun i => Score.continuous_price o t (hG i))
    (fun i => Score.continuous_both o s t (hF i) (hG i))
    (fun _ => Score.price_nonneg _ _ _) (fun _ => Score.price_nonneg _ _ _)
    (hX.price hs hm) (hY.price ht hn) (hX.score hY hs ht hd hl hl' hr)
  simpa only [fun i => recover hs ht hd (hX.continuous i) (hX.localize i)
    (hY.continuous i) (hY.localize i), fun i =>
    Single.recover hs (hX.continuous i) (hX.localize i), fun i =>
    Single.recover ht (hY.continuous i) (hY.localize i)] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
