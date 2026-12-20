module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Feature

/-! Ginibre comparison for arbitrary circle characters. The two boundary
systems need not have the same partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {A B : E → ℝ}

def partition (q : E → Charge I) (A : E → ℝ) (z : E → Circle) : ℝ :=
  ∫ x, angleWeight q A z x ∂product I

theorem partition_pos (q : E → Charge I) (A : E → ℝ) (z : E → Circle) :
    0 < partition q A z :=
  integral_exp_pos ((continuous_angleWeight q A z).integrable_of_hasCompactSupport
    (.of_compactSpace _))

def angleAverage (q : E → Charge I) (A : E → ℝ) (z : E → Circle) (F : (I → Circle) → ℝ) : ℝ :=
  (∫ x, F x * angleWeight q A z x ∂product I) / partition q A z

theorem paired_integral (q : E → Charge I) (A B : E → ℝ) (z : E → Circle)
    (F G : C(I → Circle,ℝ)) :
    (∫ x, ∫ y, (F x - G y) * (angleWeight q A 1 x * angleWeight q B z y)
      ∂product I ∂product I) =
        (∫ x, F x * angleWeight q A 1 x ∂product I) * partition q B z -
          (∫ y, G y * angleWeight q B z y ∂product I) * partition q A 1 := by
  let U := angleWeight q A 1
  let V := angleWeight q B z
  have hu : Continuous U := continuous_angleWeight _ _ _
  have hv : Continuous V := continuous_angleWeight _ _ _
  have hi (H : (I → Circle) → ℝ) (hc : Continuous H) : Integrable H (product I) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x y) : (F x - G y) * (U x * V y) = F x * U x * V y - U x * (G y * V y) := by ring
  have hj (x) :
      (∫ y, (F x - G y) * (U x * V y) ∂product I) =
        F x * U x * partition q B z - U x * ∫ y, G y * V y ∂product I := by
    simp only [he]
    rw [integral_sub ((hi _ hv).const_mul _)
      ((hi (fun y => G y * V y) (G.continuous.mul hv)).const_mul _),integral_const_mul,integral_const_mul]
    rfl
  change (∫ x, ∫ y, (F x - G y) * (U x * V y) ∂product I ∂product I) = _
  simp only [hj]
  rw [integral_sub ((hi (fun x => F x * U x) (F.continuous.mul hu)).mul_const _) ((hi _ hu).mul_const _),
    integral_mul_const,integral_mul_const]
  exact congrArg (_ - ·) (mul_comm _ _)

theorem comparison (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (v : E → Circle) (p : Charge I) (u : Circle) :
    angleAverage q B v (realTest p u) ≤ angleAverage q A 1 (realTest p 1) := by
  choose z hz using fun i => exists_square_root (v i)
  obtain ⟨w,rfl⟩ := exists_square_root u
  have hv : z*z = v := funext hz
  subst v
  let K := fun b : (I → Circle) × (I → Circle) =>
    (realTest p 1 b.1 - realTest p (w*w) b.2) *
      (angleWeight q A 1 b.1 * angleWeight q B (z*z) b.2)
  have hk : Continuous K :=
    (((realTest p 1).continuous.comp continuous_fst).sub
      ((realTest p (w*w)).continuous.comp continuous_snd)).mul
      (((continuous_angleWeight _ _ _).comp continuous_fst).mul
        ((continuous_angleWeight _ _ _).comp continuous_snd))
  have hp := ReflectionKernel.integral_nonneg (product I) (by norm_num : (0 : ℝ) ≤ 1)
    (feature q A B z) (imagTest p w)
  have he : (∫ a, ∫ b, K (a/b,a*b) ∂product I ∂product I) =
      2 * ReflectionKernel.integral (product I) 1 (feature q A B z) (feature q A B z)
        (imagTest p w) (imagTest p w) := by
    simp only [K,insertion_pair,weight_pair q hB hA z,ReflectionKernel.integral,one_mul,
      mul_assoc,integral_const_mul]
  rw [angleAverage,angleAverage,div_le_div_iff₀ (partition_pos _ _ _) (partition_pos _ _ _)]
  apply sub_nonneg.mp
  rw [← paired_integral,← integral_doubleAngles hk,he]
  exact mul_nonneg zero_le_two hp

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
