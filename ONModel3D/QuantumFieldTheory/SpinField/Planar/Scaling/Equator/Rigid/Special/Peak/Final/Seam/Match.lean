module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two rescaled readings are exact before changing the aperture and the smoothing window. -/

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

theorem P_rebase (F : Frame) (w : Window) (s t a : ℝ) :
    P (rebase F s) (resize w s) t a = P F w (t+s) a := by
  rw [P,P,one,mul_add,exp_add,show exp (3*s) = exp s^3 by rw [← exp_natCast_mul]; norm_num, mul_assoc]

theorem k_rebase (F : Frame) (w : Window) (s t a : ℝ) (x : Point 2) :
    k (rebase F s) (resize w s) t a x = k F w (t+s) a x := by
  have he : -(exp t) • x = exp (-s) • (-(exp (t+s)) • x) := by
    rw [smul_smul,mul_neg,← exp_add,show -s+(t+s) = t by ring]
  rw [k,k,he,kernel_formula,mul_add,exp_add (6*t),show exp (6*s) = exp s^6 by rw [← exp_natCast_mul]; norm_num, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
