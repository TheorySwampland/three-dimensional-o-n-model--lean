module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Measure the primitive in a larger unit while retaining the same uniform prediction constant. -/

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
variable {M K H J α ε q l b₁ n : ℝ}

theorem radial (hu : 0 < u) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    max ((u*exp s)^q) ((u*exp s)^(-q)) ≤ exp (q*s) * max (u^q) (u^(-q)) := by
  rw [mul_rpow hu.le (exp_pos _).le,mul_rpow hu.le (exp_pos _).le,← exp_mul,← exp_mul,
    mul_comm q s]
  apply max_le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le
  rw [mul_comm]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_self hq) hs))
    (le_max_right ..) (by positivity) (exp_pos _).le

theorem dilation (u s t : ℝ) :
    u*exp (t+s) = (u*exp s)*exp t := by rw [exp_add]; ring

theorem primitive (h : Primitive F.ν F.V (exp F.t) M c K q a F.A)
    (ha : 0 ≤ a) (hk : 0 ≤ K) (hq : 0 ≤ q) (hs : 0 ≤ s) (hd : 8*s ≤ c*M) :
    let G := rebase F s
    Primitive G.ν G.V (exp G.t) M (c/2) K q (a*exp (q*s)) G.A := by
  intro G
  have hi (u : ℝ) (hu : u ∈ Icc (exp (-(c/2*M))) (exp (c/2*M))) :
      u*exp s ∈ Icc (exp (-(c*M))) (exp (c*M)) := by
    have hl := mul_le_mul_of_nonneg_right hu.1 (exp_pos s).le
    have hv := mul_le_mul_of_nonneg_right hu.2 (exp_pos s).le
    rw [← exp_add] at hl hv
    exact ⟨(exp_le_exp.mpr (by linarith only [hs,hd])).trans hl,
      hv.trans (exp_le_exp.mpr (by linarith only [hs,hd]))⟩
  refine ⟨h.scalar.smul _,?_,?_,?_⟩
  · intro u hu
    change Reading F.ν (u*exp (F.t+s)/2) ((exp s)^3 • F.A)
    rw [dilation]
    exact (h.reading _ (hi u hu)).smul _
  · intro u hu
    have hp := (exp_pos _).trans_le hu.1
    change prediction ((exp s)^3 • F.A) ⌊u*exp (F.t+s)⌋₊ ≤ _
    rw [dilation,prediction_smul,abs_of_pos (by positivity : 0 < (exp s)^3)]
    refine (mul_le_mul_of_nonneg_left (h.price _ (hi u hu)) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (radial hp hq hs)
      (by positivity : 0 ≤ K*a*((u*exp s)^3)⁻¹)) (by positivity)).trans_eq ?_
    rw [mul_pow]
    field_simp
  intro u hu
  change m (u*exp (F.t+s)) ((rebase F s).defect) ≤ _
  rw [dilation]
  have he := h.residual _ (hi u hu)
  simp only [m,defect,prediction_smul,abs_of_pos (by positivity : 0 < (exp s)^4),
    ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (exp s)^4)).trans ?_
  rw [mul_left_comm,← exp_natCast_mul,← exp_add]
  push_cast
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hd])) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
