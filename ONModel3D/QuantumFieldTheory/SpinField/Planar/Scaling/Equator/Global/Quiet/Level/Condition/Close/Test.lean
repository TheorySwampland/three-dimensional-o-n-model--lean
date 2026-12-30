module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Distance
import Mathlib.Tactic.Linarith

/-! The restricted state depends, up to the two information costs,
only on the distribution of the inside region together with the collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open Equator.Prior.Square (shannon)
open Equator.Loop.Time.Light
open Strong (LatticeSpace Region)
open scoped InnerProductSpace

private theorem test {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} {a : H →L[ℂ] H} (ha : ‖a‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (h : ‖x-y‖^2 ≤ ε) : ‖expect x a - expect y a‖ ≤ 2 * √ε := by
  have ht (u : H) : ‖a u‖ ≤ ‖u‖ :=
    (a.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have h₁ : ‖⟪x-y,a x⟫_ℂ‖ ≤ ‖x-y‖ :=
    (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((ht x).trans_eq hx))
  have h₂ : ‖⟪y,a (x-y)⟫_ℂ‖ ≤ ‖x-y‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hy,one_mul]
    exact ht _
  rw [expect_apply,expect_apply,show ⟪x,a x⟫_ℂ - ⟪y,a y⟫_ℂ =
    ⟪x-y,a x⟫_ℂ + ⟪y,a (x-y)⟫_ℂ by rw [map_sub,inner_sub_left,inner_sub_right]; abel]
  have hn := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at hn
  exact (norm_add_le _ _).trans ((add_le_add (h₁.trans hn) (h₂.trans hn)).trans_eq
    (two_mul _).symm)

private theorem root_dist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b)^2 ≤ |a-b| := by
  rcases le_total a b with h|h
  · have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)
    linarith only [hm,Real.sq_sqrt ha,Real.sq_sqrt hb,neg_le_abs (a-b)]
  · have hm := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)
    linarith only [hm,Real.sq_sqrt ha,Real.sq_sqrt hb,le_abs_self (a-b)]

variable {ι : Type*} [DecidableEq ι] {ν μ : ProbabilityMeasure (ι → Bool)} {Z A B U : Finset ι}

theorem wave_dist (ν μ : ProbabilityMeasure (ι → Bool)) (U : Finset ι) :
    ‖Wave.full ν U - Wave.full μ U‖^2 ≤ ∑ p : Pattern U, |weight ν p - weight μ p| := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [Wave.full,PiLp.sub_apply,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact root_dist (weight_nonneg _ _) (weight_nonneg _ _)

theorem finite (hz : Disjoint Z A) (hb : Disjoint (Z ∪ A) B) (hu : Z ∪ A ∪ B = U)
    (hs : A ⊆ U) {ε : ℝ}
    (hν : shannon ν (Z ∪ A) + shannon ν (Z ∪ B) - shannon ν U - shannon ν Z ≤ ε)
    (hμ : shannon μ (Z ∪ A) + shannon μ (Z ∪ B) - shannon μ U - shannon μ Z ≤ ε)
    (ht : ∑ p : Pattern (Z ∪ A), |weight ν p - weight μ p| ≤ ε) :
    Read.Align.Close (Region hs) (Wave.full ν U) (Wave.full μ U) (6 * √ε) := by
  intro a ha hn
  obtain ⟨X,rfl⟩ := (Strong.Region.mem_iff hs).mp ha
  let g (ρ : ProbabilityMeasure (ι → Bool)) := attach ρ Z A B hb hu
  let v (ρ : ProbabilityMeasure (ι → Bool)) := Wave.full ρ (Z ∪ A)
  have h (ρ σ : ProbabilityMeasure (ι → Bool)) : ‖g ρ (v σ)‖ = 1 :=
    ((g ρ).norm_map _).trans (Wave.norm_full σ _)
  have h₁ := test hn (Wave.norm_full ν U) (h ν ν) ((attach_cost ν Z A B hb hu hz).trans hν)
  have h₂ := test hn (Wave.norm_full μ U) (h μ μ) ((attach_cost μ Z A B hb hu hz).trans hμ)
  have h₃ := test hn (h ν ν) (h ν μ) (show ‖g ν (v ν) - g ν (v μ)‖^2 ≤ ε by
    rw [← map_sub,LinearIsometry.norm_map]
    exact (wave_dist ν μ _).trans ht)
  have he (ρ : ProbabilityMeasure (ι → Bool)) :
      expect (g ρ (v μ)) (Wave.onRegion hs X) =
        expect (v μ) (Wave.onRegion Finset.subset_union_right X) := by
    unfold g
    rw [expect_apply,expect_apply,attach_action ρ Z A B hb hu hz hs,
      LinearIsometry.inner_map_map]
  rw [he ν,← he μ] at h₃
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₃ h₂))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
