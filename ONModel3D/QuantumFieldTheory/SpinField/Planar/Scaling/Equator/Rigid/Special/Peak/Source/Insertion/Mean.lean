module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A differentiated reading in a moving tilted law is the sum
of its own derivative and a connected magnetic insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed
open Gap.Pressure (tilted)

def cov (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) :=
  F.mean f (X * Y) - F.mean f X * F.mean f Y

def cum (F : Frame) (f : Point 2 → ℝ) (X Y Z : Observable) :=
  cov F f (X * Y) Z - cov F f X Z * F.mean f Y - F.mean f X * cov F f Y Z

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}

theorem mass_pos (hW : IsBoundedObservable (F.weight f)) :
    0 < ∫ σ, F.weight f σ ∂F.ν.toMeasure := by
  have h (σ) : 0 < F.weight f σ := Real.exp_pos _
  rw [integral_pos_iff_support_of_nonneg (fun σ => (h σ).le) (hW.integrable _),
    show Function.support (F.weight f) = Set.univ from Set.eq_univ_of_forall fun σ => (h σ).ne']
  simp

theorem mean_add (hW : IsBoundedObservable (F.weight f)) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) :
    F.mean f (X + Y) = F.mean f X + F.mean f Y := by
  simp only [Frame.mean, tilted, Pi.add_apply, add_mul,
    integral_add ((hx.mul hW).integrable _) ((hy.mul hW).integrable _), add_div]

theorem mean_sub (hW : IsBoundedObservable (F.weight f)) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) :
    F.mean f (X - Y) = F.mean f X - F.mean f Y := by
  simp only [Frame.mean, tilted, Pi.sub_apply, sub_mul,
    integral_sub ((hx.mul hW).integrable _) ((hy.mul hW).integrable _), sub_div]

theorem mean_smul (F : Frame) (f : Point 2 → ℝ) (a : ℝ) (X : Observable) :
    F.mean f (a • X) = a * F.mean f X := by
  simp only [Frame.mean, tilted, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    mul_div_assoc]

theorem cov_comm (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) :
    cov F f X Y = cov F f Y X := by
  rw [cov, cov, mul_comm X, mul_comm (F.mean f X)]

private theorem tilted_derivative {X D W Z : ℝ → Observable}
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (hx : Tangent X D)
    (hw : Tangent W (fun t => W t * Z t)) (hp : 0 < ∫ σ, W 0 σ ∂ν.toMeasure) :
    HasDerivAt (fun t => tilted ν (W t) (X t))
      (tilted ν (W 0) (D 0) + (tilted ν (W 0) (X 0 * Z 0) -
        tilted ν (W 0) (X 0) * tilted ν (W 0) (Z 0))) 0 := by
  have hh := ((hx.mul hw).integral ν).div (hw.integral ν) hp.ne'
  refine hh.congr_deriv ?_
  have hi := (hx.bounded.2.mul hw.bounded.1).integrable ν
  have hj := (hx.bounded.1.mul hw.bounded.2).integrable ν
  have ha : (∫ σ, (D 0 * W 0 + X 0 * (W 0 * Z 0)) σ ∂ν.toMeasure) =
      (∫ σ, D 0 σ * W 0 σ ∂ν.toMeasure) + ∫ σ, (X 0 * Z 0) σ * W 0 σ ∂ν.toMeasure := by
    exact (integral_add hi hj).trans (congrArg (_ + ·)
      (integral_congr_ae (Eventually.of_forall fun σ => by simp only [Pi.mul_apply]; ring)))
  rw [ha, mul_comm (W 0) (Z 0)]
  simp only [tilted, Pi.mul_apply]
  field_simp
  ring

theorem mean_derivative {f g : ℝ → Point 2 → ℝ} {X D : ℝ → Observable}
    (hρ : 0 < F.ρ) (h : Curve f g) (hx : Tangent X D) :
    HasDerivAt (fun t => F.mean (f t) (X t))
      (F.mean (f 0) (D 0) + cov F (f 0) (X 0) (F.field (g 0))) 0 :=
  tilted_derivative F.ν hx (weight_tangent hρ h) (mass_pos (weight_tangent hρ h).bounded.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
