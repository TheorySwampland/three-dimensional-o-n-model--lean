module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
import Mathlib.Tactic.Ring

/-! Directional derivative of one insertion for an optical
path. The endpoint is a scalar function of the length at the
central site, independent of the shape of the rest of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Scalar

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

def derivative (F : Frame) (u : ℝ) (W ω b : Point 2 → ℝ) :=
  let f := F.source W ω
  F.mean f (leg F u 0 f ω b) + cov F f (F.insert u 0 f ω) (F.field (driveTest F f ω b))

theorem path {L A : ℝ → Point 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hk : HasCompactSupport W) (hp : Length.Path L A) (u : ℝ) :
    HasDerivAt (fun r => F.one u 0 (F.source W (L r)) (L r))
      (derivative F u W (L 0) (A 0)) 0 := by
  let x := F.position 0
  let f := fun r => F.source W (L r)
  have hc := hp.curve hν hW hk
  have hm : Continuous (fun r => F.t + L r x) :=
    continuous_const.add (hp.value.comp (continuous_id.prodMk continuous_const))
  have hs : Continuous (fun r => f r x) :=
    hc.value.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous (fun r => A r x) :=
    hp.slope.comp (continuous_id.prodMk continuous_const)
  have he (r : ℝ) : HasDerivAt (fun r => F.correction u 0 (L r))
      (Source.Insertion.drift F.ν (F.t + L r x) * A r x) r := by
    have hn := (codim_hasDerivAt hν (F.t+L r x)).comp r ((hp.has r x).const_add F.t)
    exact ((hn.const_sub 3).const_sub (F.count u)).congr_deriv (by simp)
  have hg : Continuous (fun r => F.correction u 0 (L r)) :=
    continuous_iff_continuousAt.mpr fun r => (he r).continuousAt
  have ht : Tangent (fun r => (F.correction u 0 (L r) * f r x) • F.point x)
      (fun r => (charge F u 0 (f r) (L r) * A r x) • F.point x) := by
    refine Tangent.scaled (point_bounded hρ x) (fun r => ?_) ?_
    · refine ((he r).mul (hc.has r x)).congr_deriv ?_
      simp only [charge,driveTest,Pi.mul_apply,f,x]
      ring
    exact ((((continuous_drift hν).comp hm).mul hs).add
      (hg.mul (((continuous_codim hν).comp hm).neg.mul hs))).mul hv
  exact mean_derivative hρ hc ((bulk_tangent hρ hA hc u 0).sub ht)

theorem distribution (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hk : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u : ℝ) :
    Integrable (fun x => b x * Single.kernel F u W ω x) ∧
    derivative F u W ω b = (∫ x, b x * Single.kernel F u W ω x) +
      b 0 * singleMass F u 0 (F.source W ω) ω := by
  have he : singleDensity F u 0 (F.source W ω) ω = Single.kernel F u W ω := by
    funext x
    simp only [singleDensity,innerDensity,Single.kernel,Single.legMean,F.position_zero,sub_zero,
      mul_comm (F.point x) (bulk F u 0 (F.source W ω))]
    ring
  obtain ⟨hi,hd⟩ := single_distribution hν hρ hA hW hk ho hb u 0
  rw [he] at hi hd
  rw [F.position_zero] at hd
  exact ⟨hi,(one_derivative hν hρ hA hW hk ho hb u 0).unique hd⟩

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
