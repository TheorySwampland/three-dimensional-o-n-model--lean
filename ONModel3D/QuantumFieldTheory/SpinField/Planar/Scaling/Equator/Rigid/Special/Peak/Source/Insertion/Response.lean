module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
import Mathlib.Tactic.Ring

/-! The mixed variation of the two-hole covariance consists
of two differentiated legs and one third cumulant under the
original tilted Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed

variable {F : Frame}

theorem cov_derivative {f g : ℝ → Point 2 → ℝ} {X Y D E : ℝ → Observable}
    (hρ : 0 < F.ρ) (h : Curve f g) (hx : Tangent X D) (hy : Tangent Y E) :
    HasDerivAt (fun t => cov F (f t) (X t) (Y t))
      (cov F (f 0) (D 0) (Y 0) + cov F (f 0) (X 0) (E 0) +
        cum F (f 0) (X 0) (Y 0) (F.field (g 0))) 0 := by
  have hh := (mean_derivative hρ h (hx.mul hy)).sub
    ((mean_derivative hρ h hx).mul (mean_derivative hρ h hy))
  refine hh.congr_deriv ?_
  have h₁ : IsBoundedObservable (D 0 * Y 0) := hx.bounded.2.mul hy.bounded.1
  have h₂ : IsBoundedObservable (X 0 * E 0) := hx.bounded.1.mul hy.bounded.2
  rw [mean_add (weight_tangent hρ h).bounded.1 h₁ h₂]
  unfold cum cov
  ring

variable {W ω b : Point 2 → ℝ}

theorem one_derivative
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u : ℝ) (z : Site) :
    let f := F.source W ω
    HasDerivAt (fun r : ℝ => F.one u z (F.source W (ω + r • b)) (ω + r • b))
      (F.mean f (leg F u z f ω b) + cov F f (F.insert u z f ω) (F.field (driveTest F f ω b))) 0 := by
  simpa only [Frame.one, zero_smul, add_zero] using mean_derivative hρ (source_curve hν hW hK ho hb)
    (insert_tangent hν hρ hA hW hK ho hb u z)

theorem pair_derivative
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u v : ℝ) (z : Site) :
    let f := F.source W ω
    let X := F.insert u 0 f ω
    let Y := F.insert v z f ω
    HasDerivAt (fun r : ℝ => F.pair u v z (F.source W (ω + r • b)) (ω + r • b))
      (cov F f (leg F u 0 f ω b) Y + cov F f X (leg F v z f ω b) +
        cum F f X Y (F.field (driveTest F f ω b))) 0 := by
  simpa only [Frame.pair, Frame.one, cov, zero_smul, add_zero] using cov_derivative hρ (source_curve hν hW hK ho hb)
    (insert_tangent hν hρ hA hW hK ho hb u 0)
    (insert_tangent hν hρ hA hW hK ho hb v z)

theorem response_eq
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u v : ℝ) (z : Site) :
    let f := F.source W ω
    let X := F.insert u 0 f ω
    let Y := F.insert v z f ω
    F.response u v z W ω b = cov F f (leg F u 0 f ω b) Y + cov F f X (leg F v z f ω b) +
      cum F f X Y (F.field (driveTest F f ω b)) :=
  (pair_derivative hν hρ hA hW hK ho hb u v z).deriv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
