module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Moment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolutely summable power series of a contraction may be integrated term
by term. A moment sequence of the unit interval pairs with such a series at
most by its largest value on the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory

theorem hasSum_integral_series {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {z H : Ω → ℂ} (hz : AEStronglyMeasurable z m) (h1 : ∀ ω, ‖z ω‖ ≤ 1) (hH : Integrable H m)
    {q : ℕ → ℂ} (hq : Summable fun j => ‖q j‖) :
    HasSum (fun j => q j * ∫ ω, z ω ^ j * H ω ∂m) (∫ ω, (∑' j, q j * z ω ^ j) * H ω ∂m) := by
  have hb (j : ℕ) (ω : Ω) : ‖z ω ^ j‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h1 ω)
  have hi (j : ℕ) : Integrable (fun ω => q j * (z ω ^ j * H ω)) m :=
    (hH.bdd_mul (hz.pow j) (.of_forall (hb j))).const_mul _
  have hs : Summable fun j => ∫ ω, ‖q j * (z ω ^ j * H ω)‖ ∂m := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hq.mul_right (∫ ω, ‖H ω‖ ∂m))
    rw [← integral_const_mul]
    refine integral_mono (hi j).norm (hH.norm.const_mul _) fun ω => ?_
    dsimp only
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hb j ω))
      (norm_nonneg _)
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp only [integral_const_mul] at h
  convert h using 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← tsum_mul_right]
  exact tsum_congr fun j => mul_assoc _ _ _

/-- A sequence whose pairing with every absolutely summable power series is at
most `M` times the largest value of the series on the unit interval. -/
def Tame (M : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ q : ℕ → ℂ, (Summable fun j => ‖q j‖) → ∀ K : ℝ,
    (∀ s : Set.Icc (0:ℝ) 1, ‖∑' j, q j * ((s:ℝ):ℂ) ^ j‖ ≤ K) →
      (Summable fun j => q j * a j) ∧ ‖∑' j, q j * a j‖ ≤ K * M

namespace Tame

variable {M M' : ℝ} {a b : ℕ → ℂ}

theorem of_moments (m : FiniteMeasure (Set.Icc (0:ℝ) 1)) {a : ℕ → ℝ}
    (h : ∀ j, (∫ s, (s:ℝ) ^ j ∂(m : Measure (Set.Icc (0:ℝ) 1))) = a j) :
    Tame (a 0) (fun j => (a j : ℂ)) := by
  intro q hq K hK
  have hz : AEStronglyMeasurable (fun s : Set.Icc (0:ℝ) 1 => ((s:ℝ):ℂ))
      (m : Measure (Set.Icc (0:ℝ) 1)) :=
    (Complex.continuous_ofReal.comp continuous_subtypeVal).aestronglyMeasurable
  have hs := hasSum_integral_series hz (fun s => by
    rw [Complex.norm_real,Real.norm_of_nonneg s.2.1]
    exact s.2.2) (integrable_const (1:ℂ)) hq
  have ha (j : ℕ) : (∫ s : Set.Icc (0:ℝ) 1, ((s:ℝ):ℂ) ^ j * 1
      ∂(m : Measure (Set.Icc (0:ℝ) 1))) = a j := by
    rw [← h j,← integral_complex_ofReal]
    simp
  simp only [ha] at hs
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq]
  have hm : (m : Measure (Set.Icc (0:ℝ) 1)).real Set.univ = a 0 := by
    rw [← h 0]
    simp
  rw [← hm]
  refine norm_integral_le_of_norm_le_const (.of_forall fun s => ?_)
  rw [mul_one]
  exact hK s

theorem add (h : Tame M a) (h' : Tame M' b) : Tame (M + M') (fun j => a j + b j) := by
  intro q hq K hK
  obtain ⟨h1,h2⟩ := h q hq K hK
  obtain ⟨h3,h4⟩ := h' q hq K hK
  simp only [mul_add]
  refine ⟨h1.add h3,?_⟩
  rw [h1.tsum_add h3]
  exact (norm_add_le _ _).trans (add_le_add h2 h4)

theorem const_mul (h : Tame M a) (c : ℂ) : Tame (‖c‖ * M) (fun j => c * a j) := by
  intro q hq K hK
  obtain ⟨h1,h2⟩ := h q hq K hK
  simp only [mul_left_comm _ c]
  refine ⟨h1.mul_left c,?_⟩
  rw [tsum_mul_left,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg c)

theorem mono (h : Tame M a) (hM : M ≤ M') : Tame M' a := by
  intro q hq K hK
  obtain ⟨h1,h2⟩ := h q hq K hK
  exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_left hM
    ((norm_nonneg _).trans (hK ⟨0,by simp⟩)))⟩

end Tame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
