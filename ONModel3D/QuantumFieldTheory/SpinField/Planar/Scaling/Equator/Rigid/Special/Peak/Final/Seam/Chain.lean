module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the same innermost physical wall after moving to an intermediate logarithmic unit. -/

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

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

structure Ground (F : Frame) (M c K a q l : ℝ) : Prop where
  source : Primitive F.ν F.V (exp F.t) M c K q a F.A
  sign : 0 ≤ K
  size : 0 < a
  exponent : q ∈ Icc 0 1
  large : 0 ≤ F.t
  time : 0 ≤ c*M
  budget : exp (-(c*M/16)) ≤ a
  radius : exp (-(c*M/16)) ≤ l
  inside : exp (-(c/2*M)) ≤ l/64
  fine : 128 ≤ l*exp F.t
  smooth : 0 < F.ρ
  bound : F.ρ ≤ l^2
  polar : Polar F.V
  support : ∀ i, Reading F.ν (l/64*exp F.t/2) (F.V i)

namespace Ground

variable (h : Ground F M c K a q l)
include h

theorem slice (hs : 0 ≤ s) (hd : 8*s ≤ c*M) :
    Source.Cloud.Slice (rebase F s) K (a*exp (q*s)) q ((c/2)*M) l := by
  have hi := primitive h.source h.size.le h.sign h.exponent.1 hs hd
  have hh := exp_le_exp.mpr (le_add_of_nonneg_right hs : F.t ≤ F.t+s)
  have hl := (exp_pos _).trans_le h.radius
  have ha := mul_pos h.size (exp_pos (q*s))
  have hx : 0 ≤ c/2*M := by linarith only [h.time]
  refine ⟨fun T => ?_,ha,h.exponent.2,hx,?_,?_,?_⟩
  · exact Frame.chain_of_primitive T (add_nonneg h.large hs) hi h.sign ha.le h.exponent le_rfl
      (h.fine.trans (mul_le_mul_of_nonneg_left hh hl.le)) hx h.inside (h.polar.smul _)
      (fun i => ((h.support i).mono (by gcongr; exact le_add_of_nonneg_right hs)).smul _)
  · rw [show c/2*M/8 = c*M/16 by ring]
    exact h.budget.trans (le_mul_of_one_le_right h.size.le
      (one_le_exp (mul_nonneg h.exponent.1 hs)))
  · rw [show c/2*M/8 = c*M/16 by ring]
    exact h.radius
  exact (mul_le_of_le_one_left h.smooth.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans h.bound

theorem width (hs : 0 ≤ s) : (rebase F s).ρ ≤ F.ρ :=
  mul_le_of_le_one_left h.smooth.le (exp_le_one_iff.mpr (neg_nonpos.mpr hs))

end Ground

theorem resolution (F : Frame) (s : ℝ) :
    (rebase F s).ρ*exp (rebase F s).t = F.ρ * exp F.t := by
  simp only [rebase,exp_add,exp_neg]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
