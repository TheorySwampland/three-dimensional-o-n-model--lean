module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The contact subtraction and the masked scalar have the same scaling factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

namespace Matches

variable (h : Matches F s f g)
include h

theorem bulk_scale (u : ℝ) :
    bulk (rebase F s) (exp (-s)*u) 0 g = (exp s)^3 • bulk F u 0 f := by
  rw [bulk,bulk,(h.removed u).field]
  change (shift 0 ((exp s)^3 • F.A) * _) = _
  rw [shift_smul,smul_mul_assoc]

theorem insert_scale (hω : ψ 0 = ω 0 - s) (u : ℝ) :
    (rebase F s).insert (exp (-s)*u) 0 g ψ = (exp s)^3 • F.insert u 0 f ω := by
  have hg := h 0
  rw [smul_zero] at hg
  have hx := point F s 0
  rw [smul_zero] at hx
  rw [Source.Insertion.insert_eq,Source.Insertion.insert_eq,h.bulk_scale,
    correction hω,Frame.position_zero,Frame.position_zero,hg,hx,smul_sub,smul_smul,smul_smul]
  congr 2
  rw [sourceUnit]
  have hp := magnet_pos F s
  field_simp

theorem drive_scale (hω : ψ (exp (-s) • y) = ω y - s) :
    drive (rebase F s) g ψ (exp (-s) • y) = sourceUnit F s * drive F f ω y := by
  rw [drive,drive,hω,h y]
  simp only [rebase,show F.t+s+(ω y-s) = F.t+ω y by ring]
  ring

theorem product (X Y : Observable) (a b : ℝ) :
    (rebase F s).mean g ((a • X) * (b • Y)) = a*b*F.mean f (X*Y) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,h.mean,Source.Insertion.mean_smul]

theorem covariance (X Y : Observable) (a b : ℝ) :
    cov (rebase F s) g (a • X) (b • Y) = a*b*cov F f X Y := by
  rw [cov,cov,h.product,h.mean,h.mean,Source.Insertion.mean_smul,Source.Insertion.mean_smul]
  ring

end Matches

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
