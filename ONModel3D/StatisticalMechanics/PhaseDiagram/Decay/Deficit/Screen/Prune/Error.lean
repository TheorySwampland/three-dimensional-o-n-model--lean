module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Convex
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The conditional mean of a sample and the one of the screened sample are close when little
mass is lost. See non-gaussianity/positive/prune.md, the check in the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

theorem weighted_sq {h G : Ω → ℝ} (hh : Tame h) (h0 : ∀ ω, 0 ≤ h ω) (hG : Tame G) :
    (∫ ω, h ω * G ω ∂ρ) ^ 2 ≤ (∫ ω, h ω ∂ρ) * ∫ ω, h ω * G ω ^ 2 ∂ρ := by
  have h1 (t : ℝ) : 0 ≤ (∫ ω, h ω ∂ρ) * (t * t) + 2 * (∫ ω, h ω * G ω ∂ρ) * t +
      ∫ ω, h ω * G ω ^ 2 ∂ρ := by
    have h2 : 0 ≤ ∫ ω, h ω * (t + G ω) ^ 2 ∂ρ :=
      integral_nonneg fun ω => mul_nonneg (h0 ω) (sq_nonneg _)
    have h3 (ω : Ω) : h ω * (t + G ω) ^ 2 =
        (t * t * h ω + 2 * t * (h ω * G ω)) + h ω * G ω ^ 2 := by ring
    have i1 := (hh.integrable (μ := ρ)).const_mul (t * t)
    have i2 := ((hh.mul hG).integrable (μ := ρ)).const_mul (2 * t)
    have i3 := (hh.mul (tame_pow hG 2)).integrable (μ := ρ)
    simp only [h3] at h2
    rw [integral_add (f := fun ω => t * t * h ω + 2 * t * (h ω * G ω)) (i1.add i2) i3,
      integral_add i1 i2, integral_const_mul, integral_const_mul] at h2
    linarith
  have h4 := discrim_le_zero h1
  rw [discrim] at h4
  linarith

/-- The conditional means after the loss of the mass `1 - ∫ e`. -/
theorem mean_close {e : Ω → ℝ} {U : I → Ω → ℝ} {L : ℝ} (he : Tame e) (h0 : ∀ ω, 0 ≤ e ω)
    (h1 : ∀ ω, e ω ≤ 1) (hU : ∀ i, Tame (U i)) (hp : 1/2 ≤ ∫ ω, e ω ∂ρ)
    (hL : ∫ ω, ∑ i, U i ω ^ 2 ∂ρ ≤ L) :
    (∑ i, ((∫ ω, e ω * U i ω ∂ρ) / ∫ ω, e ω ∂ρ) ^ 2 ≤ 2 * L) ∧ (∑ i, (∫ ω, U i ω ∂ρ) ^ 2 ≤ L) ∧
      ∑ i, ((∫ ω, U i ω ∂ρ) - (∫ ω, e ω * U i ω ∂ρ) / ∫ ω, e ω ∂ρ) ^ 2 ≤
        6 * (1 - ∫ ω, e ω ∂ρ) * L := by
  set m := ∫ ω, e ω ∂ρ with hm
  have hm0 : 0 < m := by linarith
  have hU2 (i : I) := (tame_pow (hU i) 2).integrable (μ := ρ)
  have hS : ∑ i, ∫ ω, U i ω ^ 2 ∂ρ ≤ L := by rwa [← integral_finsetSum _ fun i _ => hU2 i]
  have h2 (i : I) : (∫ ω, U i ω ∂ρ) ^ 2 ≤ ∫ ω, U i ω ^ 2 ∂ρ := by
    simpa using weighted_sq (ρ := ρ) (tame_const 1) (fun _ => zero_le_one) (hU i)
  have h3 (i : I) : ((∫ ω, e ω * U i ω ∂ρ) / m) ^ 2 ≤ 2 * ∫ ω, U i ω ^ 2 ∂ρ := by
    have h4 := weighted_sq (ρ := ρ) he h0 (hU i)
    have h5 : ∫ ω, e ω * U i ω ^ 2 ∂ρ ≤ ∫ ω, U i ω ^ 2 ∂ρ :=
      integral_mono (he.mul (tame_pow (hU i) 2)).integrable (hU2 i) fun ω =>
        mul_le_of_le_one_left (sq_nonneg _) (h1 ω)
    have h6 : 0 ≤ ∫ ω, U i ω ^ 2 ∂ρ := integral_nonneg fun ω => sq_nonneg _
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine h4.trans ((mul_le_mul_of_nonneg_left h5 hm0.le).trans ?_)
    nlinarith [mul_nonneg hm0.le h6]
  have h7 (i : I) : ((∫ ω, U i ω ∂ρ) - (∫ ω, e ω * U i ω ∂ρ) / m) ^ 2 ≤
      (1 - m) * (2 * (∫ ω, U i ω ^ 2 ∂ρ) + 2 * ((∫ ω, e ω * U i ω ∂ρ) / m) ^ 2) := by
    set s := (∫ ω, e ω * U i ω ∂ρ) / m with hs
    have hsm : s * m = ∫ ω, e ω * U i ω ∂ρ := div_mul_cancel₀ _ hm0.ne'
    have t1 : Tame fun ω => 1 - e ω := tame_sub (tame_const 1) he
    have t2 : Tame fun ω => U i ω - s := tame_sub_const (hU i) s
    have h8 : ∫ ω, (1 - e ω) * (U i ω - s) ∂ρ = (∫ ω, U i ω ∂ρ) - s := by
      have h9 (ω : Ω) : (1 - e ω) * (U i ω - s) = (U i ω - s) - (e ω * U i ω - s * e ω) := by ring
      simp only [h9]
      rw [integral_sub t2.integrable
        (tame_sub (he.mul (hU i)) ((tame_const s).mul he)).integrable, integral_sub (hU i).integrable (integrable_const s), integral_sub
          (he.mul (hU i)).integrable (he.integrable.const_mul s), integral_const_mul, ← hm, hsm]
      simp
    have h10 : ∫ ω, (1 - e ω) ∂ρ = 1 - m := by
      rw [integral_sub (integrable_const 1) he.integrable]
      simp [hm]
    have h11 := weighted_sq (ρ := ρ) t1 (fun ω => sub_nonneg.mpr (h1 ω)) t2
    rw [h8, h10] at h11
    refine h11.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have h12 : ∫ ω, (2 * U i ω ^ 2 + 2 * s ^ 2) ∂ρ = 2 * (∫ ω, U i ω ^ 2 ∂ρ) + 2 * s ^ 2 := by
        rw [integral_add ((hU2 i).const_mul 2) (integrable_const _), integral_const_mul]
        simp
      rw [← h12]
      refine integral_mono (t1.mul (tame_pow t2 2)).integrable
        (((hU2 i).const_mul 2).add (integrable_const _)) fun ω => ?_
      have h13 : (1 - e ω) * (U i ω - s) ^ 2 ≤ (U i ω - s) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [h0 ω])
      have h14 := sq_nonneg (U i ω + s)
      change (1 - e ω) * (U i ω - s) ^ 2 ≤ 2 * U i ω ^ 2 + 2 * s ^ 2
      nlinarith
    · rw [← h10]
      exact integral_nonneg fun ω => sub_nonneg.mpr (h1 ω)
  have h15 : m ≤ 1 := by
    have := integral_mono (μ := ρ) he.integrable (integrable_const (1:ℝ)) h1
    simpa [hm] using this
  have h16 : ∑ i, ((∫ ω, e ω * U i ω ∂ρ) / m) ^ 2 ≤ 2 * L := by
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.mul_sum]
    linarith
  refine ⟨h16, (Finset.sum_le_sum fun i _ => h2 i).trans hS, ?_⟩
  refine (Finset.sum_le_sum fun i _ => h7 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h17 := mul_le_mul_of_nonneg_left (a := 1 - m) (show 2 * ∑ i, ∫ ω, U i ω ^ 2 ∂ρ +
    2 * ∑ i, ((∫ ω, e ω * U i ω ∂ρ) / m) ^ 2 ≤ 6 * L by linarith) (sub_nonneg.mpr h15)
  linarith

/-- The scalar products of two pairs of close vectors. -/
theorem inner_close {x x' y y' : I → ℝ} {a b : ℝ} (ha : 0 ≤ a) (h : 4 * a * b ≤ 1)
    (h1 : ∑ i, (y i - x i) ^ 2 ≤ a) (h2 : ∑ i, (y' i - x' i) ^ 2 ≤ a) (h3 : ∑ i, y' i ^ 2 ≤ b)
    (h4 : ∑ i, x i ^ 2 ≤ b) : |∑ i, y i * y' i| ≤ |∑ i, x i * x' i| + 1 := by
  have h5 : ∑ i, y i * y' i = ∑ i, x i * x' i +
      (∑ i, (y i - x i) * y' i + ∑ i, x i * (y' i - x' i)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h6 {s t : I → ℝ} (hs : ∑ i, s i ^ 2 ≤ a) (ht : ∑ i, t i ^ 2 ≤ b) :
      |∑ i, s i * t i| ≤ 1/2 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ s t).trans ?_
    refine (mul_le_mul hs ht (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha).trans ?_
    linarith
  have h7 := h6 h1 h3
  have h8 := h6 h2 h4
  simp only [mul_comm (_ - x' _)] at h8
  rw [h5]
  refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
