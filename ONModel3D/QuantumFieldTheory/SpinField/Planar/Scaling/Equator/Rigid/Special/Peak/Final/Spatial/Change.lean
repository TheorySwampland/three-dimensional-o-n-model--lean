module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact change of variables from the physical sampling
point to the original path parameter. The Jacobian cancels
the one in the definition of the density. -/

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

variable {n A C : ℝ}

theorem diagonal_eq (F : Frame) (w : Window) (n t : ℝ) (hs : 0 < s)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ y, body F w n t s u y y) = diagonal F w n t s u := by
  rw [← integral_moving t hs.le hu,diagonal]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hj := jacobian_pos t hs.le x hu
  simp only [body,original_moving t hs.le hu]
  field_simp

theorem sample_eq (F : Frame) (w : Window) (t : ℝ) (hs : 0 < s)
    (hu : u ∈ Icc (0:ℝ) 1) (hn : 0 ≤ n) (hh : h ∈ Ioc (0:ℝ) (1/100))
    (hd : h ≤ exp (-n)) (x z : Point 2) :
    jacobian t s x u * Approx.sample (body F w n t s u)
        (width t s u) (shear t s u h) h (moving t s x u) z =
      outer t s n x u * (Source.Lattice.direction t s h x u z * response F w t s x u z) := by
  simp only [Approx.sample,body,width,shear,original_moving t hs.le hu]
  by_cases he : Source.Cap.window n (atPoint s x) = 0
  · simp only [density,outer,he,zero_mul,zero_div,mul_zero]
  have hp := Source.Lattice.active_gap hn hd he
  rw [← centered_sensor t hs hu hh hp.le]
  have hj := jacobian_pos t hs.le x hu
  unfold density outer
  field_simp

theorem tested_eq (F : Frame) (w : Window) (t : ℝ) (hs : 0 < s)
    (hu : u ∈ Icc (0:ℝ) 1) (hn : 0 ≤ n) (hh : h ∈ Ioc (0:ℝ) (1/100))
    (hd : h ≤ exp (-n)) :
    (∫ y, ∫ z, Approx.sample (body F w n t s u)
        (width t s u) (shear t s u h) h y z) = tested F w n t s h u := by
  rw [← integral_moving t hs.le hu,tested]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [row,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => sample_eq F w t hs hu hn hh hd x z)

theorem error (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    (hn : 0 ≤ n) (hd : h ≤ exp (-n)) (hc : 1 ≤ C) (hf : UniformForm C)
    (ha : ready F w A n t s h u) :
    |tested F w n t s h u - diagonal F w n t s u| ≤ Approx.loss C*A^7*√h := by
  have hi := Approx.Data.error ha hc hf
  have hh : h ∈ Ioc (0:ℝ) (1/100) := ⟨Approx.Data.positive ha,Approx.Data.tiny ha⟩
  rwa [tested_eq F w t hs hu hn hh hd,diagonal_eq F w n t hs hu] at hi

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
