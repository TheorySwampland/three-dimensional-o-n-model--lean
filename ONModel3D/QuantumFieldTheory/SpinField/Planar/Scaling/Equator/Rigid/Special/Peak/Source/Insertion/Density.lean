module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
import Mathlib.Tactic.Ring

/-! An integrated field can be replaced by point readings inside
each tilted mean, covariance and third cumulant. The representation
retains integrability of its signed density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed
open Gap.Pressure (tilted)

structure Density (F : Frame) (g : Point 2 → ℝ) (r : Observable → ℝ) : Prop where
  integrable : Integrable (fun x => g x * r (F.point x))
  value : r (F.field g) = ∫ x, g x * r (F.point x)

namespace Density

variable {F : Frame} {f g : Point 2 → ℝ} {r s : Observable → ℝ} {X Y : Observable}

theorem sub (h : Density F g r) (k : Density F g s) : Density F g (fun X => r X - s X) := by
  constructor
  · simpa only [mul_sub] using (h.integrable.sub' k.integrable)
  · simp only [mul_sub, integral_sub h.integrable k.integrable, h.value, k.value]

theorem mul_const (h : Density F g r) (c : ℝ) : Density F g (fun X => r X * c) := by
  constructor
  · simpa only [mul_assoc] using h.integrable.mul_const c
  · simp only [← mul_assoc, integral_mul_const, h.value]

theorem const_mul (h : Density F g r) (c : ℝ) : Density F g (fun X => c * r X) := by
  simpa only [mul_comm c] using h.mul_const c

theorem average (hρ : 0 < F.ρ) (hg : Integrable g)
    (hw : IsBoundedObservable (F.weight f)) (hX : IsBoundedObservable X) :
    Density F g (fun Z => F.mean f (Z * X)) := by
  let A := X * F.weight f
  have ha : IsBoundedObservable A := hX.mul hw
  have hi := (point_mixed hρ hg ha).integral_prod_left
  have he := field_mixed hρ hg ha
  constructor
  · refine (hi.div_const (∫ σ, F.weight f σ ∂F.ν.toMeasure)).congr ?_
    filter_upwards with x
    simp only [Function.uncurry, A, Frame.mean, tilted, Pi.mul_apply, mul_assoc,
      integral_const_mul, mul_div_assoc]
  · simp only [Frame.mean, tilted, Pi.mul_apply, mul_assoc, ← mul_div_assoc, integral_div]
    exact congrArg (· / (∫ σ, F.weight f σ ∂F.ν.toMeasure)) he

theorem product_cov (hρ : 0 < F.ρ) (hg : Integrable g)
    (hw : IsBoundedObservable (F.weight f)) (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) :
    Density F g (fun Z => cov F f (Z * X) Y) := by
  have hx : IsBoundedObservable (X * Y) := hX.mul hY
  simpa only [cov, mul_assoc] using
    (average hρ hg hw hx).sub ((average hρ hg hw hX).mul_const (F.mean f Y))

theorem covariance (hρ : 0 < F.ρ) (hg : Integrable g)
    (hw : IsBoundedObservable (F.weight f)) (hX : IsBoundedObservable X) :
    Density F g (fun Z => cov F f X Z) := by
  have h₁ : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  have he : (fun Z => cov F f X Z) = (fun Z => cov F f (Z * 1) X) := by
    funext Z
    rw [mul_one, cov_comm]
  rw [he]
  exact product_cov hρ hg hw h₁ hX

theorem cumulant (hρ : 0 < F.ρ) (hg : Integrable g)
    (hw : IsBoundedObservable (F.weight f)) (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) :
    Density F g (fun Z => cum F f X Y Z) := by
  have hx : IsBoundedObservable (X * Y) := hX.mul hY
  exact ((covariance hρ hg hw hx).sub ((covariance hρ hg hw hX).mul_const (F.mean f Y))).sub
    ((covariance hρ hg hw hY).const_mul (F.mean f X))

end Density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
