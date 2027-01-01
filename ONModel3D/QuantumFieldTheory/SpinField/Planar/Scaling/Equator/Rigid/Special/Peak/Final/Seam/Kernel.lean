module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The full off-diagonal reading, including the local correction for points inside the hole, has degree six. -/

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

theorem leg (h : Matches F s f g) (hω : ψ 0 = ω 0 - s) (u : ℝ) (y : Point 2) :
    Single.legMean (rebase F s) (exp (-s)*u) g ψ (exp (-s) • y) =
      (exp s)^3 * magnet F s * Single.legMean F u f ω y := by
  rw [Single.legMean,Single.legMean,h.insert_scale hω,h.bulk_scale,point,cut_scale,
    h.covariance,h.product]
  ring

theorem one (F : Frame) (w : Window) (s t a : ℝ) :
    Single.one (rebase F s) (resize w s) t a 0 =
      (exp s)^3 * Single.one F w (t+s) a 0 := by
  have h := matching F w s t a
  have hω := length_scale s t a 0
  rw [smul_zero] at hω
  rw [Single.one,Single.one,Frame.one,Frame.one,
    show (resize w s).u = exp (-s)*w.u by rfl,h.insert_scale hω,h.mean,
    Source.Insertion.mean_smul]

theorem kernel_formula (F : Frame) (w : Window) (s t a : ℝ) (y : Point 2) :
    Single.kernel (rebase F s) (resize w s).u (Single.window (resize w s) 0)
        (Single.length t a 0) (exp (-s) • y) =
      (exp s)^6 * Single.kernel F w.u (Single.window w 0) (Single.length (t+s) a 0) y := by
  have h := matching F w s t a
  have hω := length_scale s t a 0
  rw [smul_zero] at hω
  let A := Single.field (rebase F s) (resize w s) t a 0
  let Z := Single.field F w (t+s) a 0
  change drive (rebase F s) A (Single.length t a 0) (exp (-s) • y) *
    Single.legMean (rebase F s) (exp (-s)*w.u) A (Single.length t a 0) (exp (-s) • y) =
    (exp s)^6 * (drive F Z (Single.length (t+s) a 0) y *
      Single.legMean F w.u Z (Single.length (t+s) a 0) y)
  rw [h.drive_scale (length_scale s t a y),leg h hω,sourceUnit]
  have hp := magnet_pos F s
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
