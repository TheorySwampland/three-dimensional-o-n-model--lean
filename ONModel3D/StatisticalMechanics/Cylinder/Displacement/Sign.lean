module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Observable
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Box

/-! The normalized finite Ising sign average, including negative input amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

variable {P Q : (V → ℤˣ) → ℝ}

theorem sign_const (J : V → V → ℝ) (ℓ a : V → ℝ) (c : ℝ) :
    signMean J ℓ (fun _ => c) a = c := by
  have he := signSum_const_mul (J := J) (ℓ := ℓ) c (fun _ => 1) a
  simp only [mul_one] at he
  rw [signMean,he,mul_div_assoc]
  exact (congrArg (c * ·) (div_self (mass_pos (J := J) (ℓ := ℓ) a).ne')).trans (mul_one _)

theorem sign_mono (a : V → ℝ) (h : ∀ s, P s ≤ Q s) :
    signMean J ℓ P a ≤ signMean J ℓ Q a :=
  div_le_div_of_nonneg_right (signSum_mono h a) (mass_pos a).le

theorem abs_sign_le (J : V → V → ℝ) (ℓ a : V → ℝ) (h : ∀ s, |P s| ≤ C) :
    |signMean J ℓ P a| ≤ C := by
  rw [abs_le]
  exact ⟨(sign_const J ℓ a (-C)).symm.trans_le (sign_mono _ fun s => (abs_le.mp (h s)).1),
    (sign_mono _ fun s => (abs_le.mp (h s)).2).trans_eq (sign_const J ℓ a C)⟩

omit [Fintype V] [DecidableEq V] in
theorem signed_twice (s z : V → ℤˣ) (a : V → ℝ) :
    signed s (signed z a) = signed (s*z) a := by
  funext i
  simp [signed,mul_assoc]

omit [Fintype V] [DecidableEq V] in
theorem sign_abs (a : V → ℝ) : ∃ s : V → ℤˣ, signed s a = fun i => |a i| := by
  refine ⟨fun i => if 0 ≤ a i then 1 else -1,?_⟩
  funext i
  by_cases h : 0 ≤ a i
  · simp [signed,h,abs_of_nonneg h]
  · simp [signed,h,abs_of_neg (lt_of_not_ge h)]

theorem sign_shift (J : V → V → ℝ) (ℓ a : V → ℝ) (P : (V → ℤˣ) → ℝ) (s : V → ℤˣ) :
    signMean J ℓ (fun z => P (z*s)) (signed s a) = signMean J ℓ P a := by
  rw [signMean,signMean,mass_signed,signSum,signSum]
  congr 2
  exact Fintype.sum_equiv (Equiv.mulRight s) _ _ fun z => by rw [signed_twice]; rfl

theorem sign_linear (J : V → V → ℝ) (ℓ a : V → ℝ) (c : ℝ) (P : (V → ℤˣ) → ℝ) :
    signMean J ℓ (fun s => c * P s) a = c * signMean J ℓ P a := by
  rw [signMean, signMean, signSum_const_mul,mul_div_assoc]

theorem sign_sub (J : V → V → ℝ) (ℓ a : V → ℝ) (P Q : (V → ℤˣ) → ℝ) :
    signMean J ℓ (fun s => P s - Q s) a = signMean J ℓ P a - signMean J ℓ Q a := by
  simp only [signMean,signSum,sub_mul, Finset.sum_sub_distrib,sub_div]

theorem sign_sum {ι : Type} (J : V → V → ℝ) (ℓ a : V → ℝ) (s : Finset ι)
    (P : ι → (V → ℤˣ) → ℝ) :
    signMean J ℓ (fun z => ∑ i ∈ s, P i z) a = ∑ i ∈ s, signMean J ℓ (P i) a := by
  simp only [signMean,signSum_sum,Finset.sum_div]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
