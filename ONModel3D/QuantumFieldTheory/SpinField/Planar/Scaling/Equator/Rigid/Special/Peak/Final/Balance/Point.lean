module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Elapsed.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Response
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two contact masses cancel at each positive
curvature. Only the difference of shifted kernels is kept on
the spherical annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Balance

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange (dilation Joint)
open Elapsed (mask difference)
variable {n x C D J K H : ℝ} {a : ℝ → ℝ → ℝ}

def delay (F : Frame) (w : Window) (n t s : ℝ) :=
  ∫ x, mask n s x * difference F w t s x

def annulus (F : Frame) (w : Window) (n t s : ℝ) :=
  (∫ x, mask n s x * Spatial.left F w t s x) -
    (∫ x, mask n s x * Seam.k F w (shiftTime t s x) s x)

def remainder (F : Frame) (w : Window) (n h : ℝ) (a : ℝ → ℝ → ℝ) (t s : ℝ) :=
  Phase.averaged F w h t s - Scalar.rate F w t s - delay F w n t s -
    Step.speed a (Fixed.pressure F w) (Scalar.slope F w) t s

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f) (hs : 0 < s)
include hν hρ hA hw hs

theorem difference_eq (n t : ℝ) :
    exp (3*t)*(∫ y, Diagonal.reference F w n t s y) =
      (∫ x, Seam.k F w t s x) + annulus F w n t s + delay F w n t s := by
  have hl := Diagonal.masked (Diagonal.left_continuous hν hρ hA hw t hs.le) n hs
  have hi := Diagonal.k_integrable hν hρ hA hw t hs.le
  have hk := Diagonal.masked (Scalar.continuous_point hν hρ hA hw t hs.le) n hs
  have hu := Diagonal.shifted hν hρ hA hw n t hs
  rw [Diagonal.scale,annulus,delay]
  simp only [difference,mul_sub]
  rw [integral_add hi (hl.sub' hk),integral_sub hl hk,integral_sub hu hk]
  ring

theorem point (n h t : ℝ) (a : ℝ → ℝ → ℝ) :
    remainder F w n h a t s =
      Diagonal.residual F w n h t s + (annulus F w n t s - a t s) := by
  have hh := Scalar.dilation_identity hν hρ hA hw t hs
  rw [remainder,Step.speed,dilation,Fixed.pressure,Fixed.positive _ hs,
    Diagonal.residual,difference_eq hν hρ hA hw hs]
  unfold dilation at hh
  linear_combination -hh

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
