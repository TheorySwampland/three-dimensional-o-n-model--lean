module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Adjustment.Translation

/-! Parameterize the two endpoint measurements by the
same family. The second argument is always a true point on
the fixed lattice, even when the first argument moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion
open Source.Lattice (Window direction outer)
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Spatial

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

def time (t s : ℝ) (x : Point 2) (u : ℝ) := t + log (U s x u)

def center (t s : ℝ) (x : Point 2) (u : ℝ) :=
  (exp t * U s x u) • (u • x)

def response (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) (u : ℝ) :=
  Single.kernel F w.u (Single.window w (center t s x u)) (lengthLog t s x u)

def density (n t s : ℝ) (x : Point 2) (u : ℝ) :=
  Source.Cap.window n (atPoint s x) * (exp (6*t) * J s x u ^ 6)

def body (F : Frame) (w : Window) (n t s u : ℝ) (y z : Point 2) :=
  let x := original t s u y
  density n t s x u / jacobian t s x u * response F w t s x u z

def width (t s u : ℝ) (y : Point 2) := breadth t s (original t s u y) u

def shear (t s u h : ℝ) (y : Point 2) := skew (atPoint s (original t s u y)) u h

def row (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) (u : ℝ) :=
  ∫ z, Source.Lattice.direction t s h x u z * response F w t s x u z

def tested (F : Frame) (w : Window) (n t s h u : ℝ) :=
  ∫ x, outer t s n x u * row F w t s h x u

def diagonal (F : Frame) (w : Window) (n t s u : ℝ) :=
  ∫ x, density n t s x u * response F w t s x u (moving t s x u)

def ready (F : Frame) (w : Window) (A n t s h u : ℝ) :=
  Approx.Data A h (body F w n t s u) (width t s u) (shear t s u h)

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
