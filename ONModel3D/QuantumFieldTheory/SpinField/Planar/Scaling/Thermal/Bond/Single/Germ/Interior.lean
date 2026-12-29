module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Iterated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use one fixed real pair on any measured magnetic cluster. The exterior
projection, the unit norm and the exterior separation calibration follow
from the magnetic law itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)

open Dose.Recovery (candidate Window)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Outer (calibratedPulse seed seed_windows seed_support)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q))
include hν hS hf hw h hg

theorem interior
    (hr : Barrier.Saturated ν hS f Q ((calibratedPulse Q hg (candidate f Q) seed).chain
      (dimension f Q) (candidate f Q))) : Window h hS := by
  have H := seed_windows
  have hx := seed_support Q hg (candidate f Q)
  obtain ⟨v,hl,hn⟩ := Uniqueness.Rank.Radial.Wall.unit_limit hν hS hf hw h hg
    H.inner hx (by norm_num) (by norm_num)
  have ht := Outer.iterated hν hS hf hw h hg H.inner H.near H.origin
  have hp : 0 < (calibratedPulse Q hg (candidate f Q) seed).gain := by
    obtain ⟨_,hl'⟩ := Outer.level hν hS hf hw h hg
    obtain ⟨_,hs⟩ := Growth.of_twist hν Current.bounded_twist
    have hb := Bond.Stationary.factor_pos (hs.unit hν hS hf h.cluster)
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) _) (sq_pos_of_pos hb))
      (Outer.strength_pos hl' H.inner)
  exact window hν hS hf hw h (by norm_num : (0:ℝ) < 27/256) hx H.inner.admissible hp hl hn ht hr

omit h hg in
theorem annular
    (hr : ∀ Q ∈ clusterLaws ν S f, ∀ hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q),
      Barrier.Saturated ν hS f Q ((calibratedPulse Q hg (candidate f Q) seed).chain
        (dimension f Q) (candidate f Q))) : Dose.Recovery.Annular ν hS f := by
  intro Q hQ
  obtain ⟨u,h⟩ := (Uniqueness.realizes_iff hν hS hf).mp hQ
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hf hQ
  have hg := Dose.Sphere.Scale.geometry hν hS hf h hs hc
  exact ⟨u,h,interior hν hS hf hw h hg (hr Q hQ hg)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
