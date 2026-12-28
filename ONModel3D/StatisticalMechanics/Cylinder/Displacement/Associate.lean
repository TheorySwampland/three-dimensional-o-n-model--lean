module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Boolean

/-! A finite covariance bound for functions of local signs, valid for arbitrary coordinate choices. -/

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

theorem sign_cov_nonneg (hJ : ∀ i j, 0 ≤ J i j) (ℓ : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hP : DependsOn P (A : Set V)) (hc : ∀ s, |P s| ≤ C)
    (hQ : DependsOn Q (B : Set V)) (hd : ∀ s, |Q s| ≤ D) :
    |signMean J ℓ (fun s => P s * Q s) a - signMean J ℓ P a * signMean J ℓ Q a| ≤
      C * D * ∑ i ∈ A, ∑ j ∈ B, covariance J ℓ a i j := by
  have h₁ : DependsOn (fun s => P (bits s)) (A : Set V) :=
    fun _ _ he => hP fun i hi => congrArg Color.unitEquiv (he i hi)
  have h₂ : DependsOn (fun s => Q (bits s)) (B : Set V) :=
    fun _ _ he => hQ fun i hi => congrArg Color.unitEquiv (he i hi)
  have h₃ (i j : V) : 0 ≤ links J a i j :=
    div_nonneg (mul_nonneg (hJ _ _) (mul_nonneg (ha _) (ha _))) zero_le_two
  simp only [sign_bits,covariance_bits]
  refine (Local.abs_cov_le h₃ (ℓ*a) h₁ (fun s => hc (bits s)) h₂ (fun s => hd (bits s))).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum
    fun _ _ => le_abs_self _) (mul_nonneg ((abs_nonneg _).trans (hc 1)) ((abs_nonneg _).trans (hd 1)))

theorem sign_cov (hJ : ∀ i j, 0 ≤ J i j) (ℓ a : V → ℝ)
    (hP : DependsOn P (A : Set V)) (hc : ∀ s, |P s| ≤ C)
    (hQ : DependsOn Q (B : Set V)) (hd : ∀ s, |Q s| ≤ D) :
    |signMean J ℓ (fun s => P s * Q s) a - signMean J ℓ P a * signMean J ℓ Q a| ≤
      C * D * ∑ i ∈ A, ∑ j ∈ B, covariance J ℓ (fun x => |a x|) i j := by
  obtain ⟨z,hz⟩ := sign_abs a
  have h₁ : DependsOn (fun s => P (s*z)) (A : Set V) :=
    fun _ _ he => hP fun i hi => by simp only [Pi.mul_apply,he i hi]
  have h₂ : DependsOn (fun s => Q (s*z)) (B : Set V) :=
    fun _ _ he => hQ fun i hi => by simp only [Pi.mul_apply,he i hi]
  rw [← hz, ← sign_shift J ℓ a _ z, ← sign_shift J ℓ a P z, ← sign_shift J ℓ a Q z]
  exact sign_cov_nonneg hJ ℓ (fun i => by rw [hz]; exact abs_nonneg _)
    h₁ (fun _ => hc _) h₂ (fun _ => hd _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
