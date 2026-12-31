module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform localization radius for all partial products at one total rapidity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open UniqueCFT.Modular.Inclusion (Kinematics boostAt boostAt_eq)
open UniqueCFT.Modular (standard unitary unitary_add unitary_neg unitary_zero)
open UniqueCFT.Geometry.Pulse (plane_develop)

namespace Stride
def axis (G : Ground H) (s : ℝ) := unitary (standard G.base.1 G.base.2) s

theorem axis_add (G : Ground H) (s t : ℝ) : axis G (s+t) = axis G s * axis G t :=
  unitary_add _ _ _

theorem axis_pow (G : Ground H) (s : ℝ) (n : ℕ) : axis G s ^ n = axis G (n*s) := by
  induction n with
  | zero => simp [axis,unitary_zero]
  | succ n ih => rw [pow_succ,ih,← axis_add,Nat.cast_succ,add_mul,one_mul]

theorem axis_inv (G : Ground H) (s : ℝ) : (axis G s)⁻¹ = axis G (-s) :=
  (unitary_neg _ _).symm

theorem axis_eq (G : Ground H) (s : ℝ) :
    axis G s = boostAt G.vacuum (G.net.cut 0) (exp s) := by
  rw [boostAt_eq G.base,Real.log_exp]
  rfl

theorem axis_carries (K : Kinematics G) (s : ℝ) : Carries G (axis G s) (boost (exp s)) := by
  rw [axis_eq]
  exact Carries.vacuum K (exp_pos s)

structure Span (G : Ground H) (U : Motion H) (s : ℝ) : Prop where
  carry : Carries G U (boost (exp |s|))

theorem span_iff : Span G U s ↔ Carries G U (boost (exp s)) := by
  have he : Span G U s ↔ Carries G U (boost (exp |s|)) := ⟨fun p => p.carry,fun p => ⟨p⟩⟩
  rw [he]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,Real.exp_neg]
  exact ⟨fun p => by
    have hu : Carries G U (boost (exp s)⁻¹⁻¹) := fun ha hb => p.reverse ha hb
    rw [inv_inv] at hu
    intro A B
    exact hu,fun p => p.reverse⟩

theorem Span.pow (p : Span G U s) (k : ℕ) : Span G (U^k) (k*s) := by
  induction k with
  | zero =>
    constructor
    simp only [pow_zero,Nat.cast_zero,zero_mul,abs_zero,Real.exp_zero]
    intro A B ha hb h
    rw [conjugate_one]
    apply UniqueCFT.Entropy.Pulse.planeNet_monotone
    intro x hx
    have he : plane x ∈ develop B := by simpa [boost] using h x hx
    exact show x ∈ B from (UniqueCFT.Geometry.Pulse.plane_develop B) ▸
      (show x ∈ plane ⁻¹' develop B from he)
  | succ k ih =>
    rw [pow_succ]
    constructor
    have he : |(↑(k+1):ℝ)*s| = |(k:ℝ)*s|+|s| := by
      rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [he,Real.exp_add]
    intro A B
    exact Carries.advance (fun ha hb => ih.carry ha hb) (fun ha hb => p.carry ha hb) (Real.one_le_exp_iff.mpr (abs_nonneg _))
      (Real.one_le_exp_iff.mpr (abs_nonneg _))

def reach (t r : ℝ) := 3*(exp |t| * r)

theorem Span.ball (p : Span G U s) (hs : |s| ≤ |t|) (r : ℝ) :
    conjugate U (𝓜 (Metric.ball 0 r)) ≤ 𝓜 (Metric.ball 0 (reach t r)) := by
  refine p.carry isOpen_ball isOpen_ball ?_
  intro z hz y hy
  rw [mem_ball,dist_zero_right] at hz ⊢
  have hr := (norm_nonneg _).trans_lt hz
  have h₁ : 1 ≤ exp |s| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have h₂ : r ≤ exp |t| * r := le_mul_of_one_le_left hr.le
    (Real.one_le_exp_iff.mpr (abs_nonneg _))
  have hq : abs (z.im / exp |s|) < exp |t| * r := by
    rw [abs_div,abs_of_pos (exp_pos _)]
    exact (div_le_self (abs_nonneg _) h₁).trans_lt
      (((Complex.abs_im_le_norm z).trans_lt hz).trans_le h₂)
  have hv : abs (exp |s| * z.im) < exp |t| * r := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (Real.exp_le_exp.mpr hs)
      ((Complex.abs_im_le_norm z).trans_lt hz) (abs_nonneg _) (exp_pos _)
  have hh := shadow_dist hy hq hv
  change |y.re-z.re| < _ ∧ _ at hh
  unfold reach
  linarith only [Complex.norm_le_abs_re_add_abs_im y,hh.1,hh.2,abs_sub_abs_le_abs_sub y.re z.re,
    Complex.abs_re_le_norm z,hz,h₂]

end Stride
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
