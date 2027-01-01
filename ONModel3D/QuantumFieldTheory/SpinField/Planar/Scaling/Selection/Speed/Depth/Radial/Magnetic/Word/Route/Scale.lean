module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A linear number of coarse steps contains the initial exponential box, while a single larger exponent accommodates all fine supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Real (exp)
open Filter

def depth (B j : ℕ) := 2*(B+1)*j

theorem domain (B j : ℕ) : Probe.size B j ≤ 2^(depth B j) := by
  apply Nat.ceil_le.mpr
  have h₂ : Real.exp 1 ≤ (2:ℝ)^2 := Real.exp_one_lt_three.le.trans (by norm_num)
  have h₀ := pow_le_pow_left₀ (Real.exp_pos _).le h₂ (B*j)
  rw [← Real.exp_natCast_mul,mul_one,Nat.cast_mul,← pow_mul] at h₀
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine h₀.trans (pow_le_pow_right₀ one_le_two ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right j (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem full (D E L : ℕ) (h : combine (radius L 0) m ≤ j^E) :
    (combine (radius L (D*j)) m:ℝ) ≤ exp (((D+E:ℕ):ℝ)*j) := by
  have h₀ : 1 ≤ 2^(D*j) := one_le_pow₀ (by decide : 1 ≤ (2:ℕ))
  have h₁ : radius L (D*j) ≤ 2^(D*j) * radius L 0 := by
    rw [radius,radius,pow_zero,mul_add,mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h₀) _
  have h₂ : combine (radius L (D*j)) m ≤ 2^(D*j) * combine (radius L 0) m := by
    rw [combine,combine,mul_add,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.le_mul_of_pos_left _ h₀)
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (h₂.trans (Nat.mul_le_mul_left _ h))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h₃
  have h₄ : (2:ℝ)^(D*j) ≤ exp ((D:ℝ)*j) := by
    have he : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    have hu := pow_le_pow_left₀ zero_le_two he (D*j)
    rwa [← Real.exp_natCast_mul,mul_one,Nat.cast_mul] at hu
  have h₅ : (j:ℝ)^E ≤ exp ((E:ℝ)*j) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) _
  rw [Nat.cast_add,add_mul,Real.exp_add]
  exact h₃.trans (mul_le_mul h₄ h₅ (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)

theorem ample (m B : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ j in atTop, Capacity m C j (depth B j) (budget B j (depth B j)) := by
  let D := 2*(B+1)
  let C := D+(B+11)
  refine ⟨C,by unfold C; omega,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (width m),eventually_ge_atTop D]
    with j hj hw hd
  have hj' : 1 ≤ j := by omega
  have h₀ : depth B j ≤ j^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right j hd
  obtain ⟨ha,hb⟩ := degree B hj hw h₀
  have he := ha.trans (Nat.pow_le_pow_right hj' (show B+11 ≤ C from Nat.le_add_left ..))
  have hf : j + depth B j ≤ C*j := by
    change j + D*j ≤ C*j
    rw [add_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  refine ⟨hj',hf,(le_combine ..).trans he,?_,full D _ _ ha,hb.trans
    (Nat.pow_le_pow_right hj' (Nat.le_add_left ..))⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_add_left ..))) _).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
