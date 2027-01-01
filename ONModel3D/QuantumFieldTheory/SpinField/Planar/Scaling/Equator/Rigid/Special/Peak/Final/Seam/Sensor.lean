module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Unit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Change variables inside the mollifier and use exactly the same spin configuration. -/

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

theorem kernel_scale (s ρ : ℝ) (y : Point 2) :
    kernel (exp (-s)*ρ) (exp (-s) • y) = (exp s)^3 * kernel ρ y := by
  rw [kernel,kernel,smul_smul,show (exp (-s)*ρ)⁻¹ * exp (-s) = ρ⁻¹ by rw [mul_inv]; field_simp]
  simp only [mul_inv,mul_pow,exp_neg,inv_pow,inv_inv]
  ring

theorem scale_integral (s : ℝ) (f : Point 2 → ℝ) :
    (∫ y, f (exp (-s) • y)) = (exp s)^3 * ∫ y, f y := by
  rw [Measure.integral_comp_smul,show Module.finrank ℝ (Point 2) = 3 by simp [Point],
    abs_inv,abs_pow,abs_of_pos (exp_pos _),smul_eq_mul,← inv_pow,← exp_neg,neg_neg]

theorem point (F : Frame) (s : ℝ) (x : Point 2) :
    (rebase F s).point (exp (-s) • x) = magnet F s • F.point x := by
  funext ξ
  have he := scale_integral s (fun y => kernel (exp (-s)*F.ρ) y *
    ((ξ (Collision.cell (spacing (F.t+s)) (exp (-s) • x-y))).val 0 / amp F.ν (F.t+s)))
  change _ = (exp s)^3 * (rebase F s).point (exp (-s) • x) ξ at he
  apply mul_left_cancel₀ (pow_ne_zero 3 (exp_pos s).ne')
  rw [← he,Pi.smul_apply,smul_eq_mul,Frame.point,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [kernel_scale,← smul_sub,cell,magnet]
  have h := amp_pos F.ν F.t
  have h' := amp_pos F.ν (F.t+s)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
