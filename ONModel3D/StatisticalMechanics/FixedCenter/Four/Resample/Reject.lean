module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Plan

/-! Conditional rejection probability for one edge and its sum over the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Five.Angular (Flow)
open Leaf (Side)
open scoped ENNReal

variable [Fintype V] [Fintype E] [DecidableEq E]
variable (G : Graph N V E) (t : E → ℝ) {C K R a b : ℝ}

variable (C K R)

omit [DecidableEq E] in
theorem hasSum_reject (hΔ : 0 < Δ) (e : E) (ω : World N V E m) :
    HasSum (fun n => arrow G t Δ ω n * (1 - Label.keep C K R n ω e))
      (reject G t Δ C K R e ω) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (arrow_nonneg G t hΔ ω n)
    (sub_nonneg.mpr (Label.keep_le_one C K R n ω e)))
    (fun n => mul_le_of_le_one_right (arrow_nonneg G t hΔ ω n)
      (sub_le_self _ (Label.keep_nonneg C K R n ω e))) (hasSum_arrow G t hΔ ω).summable

omit [DecidableEq E] in
theorem reject_le (hΔ : 0 < Δ) (e : E) (ω : World N V E m) :
    0 ≤ reject G t Δ C K R e ω ∧ reject G t Δ C K R e ω ≤ 1 :=
  ⟨tsum_nonneg fun n => mul_nonneg (arrow_nonneg G t hΔ ω n)
    (sub_nonneg.mpr (Label.keep_le_one C K R n ω e)),
    hasSum_le (fun n => mul_le_of_le_one_right (arrow_nonneg G t hΔ ω n)
      (sub_le_self _ (Label.keep_nonneg C K R n ω e)))
      (hasSum_reject G t C K R hΔ e ω) (hasSum_arrow G t hΔ ω)⟩

omit [DecidableEq E] in
theorem measurable_reject (m : ℕ) (Δ : ℝ) (e : E) :
    Measurable (reject G t (m := m) Δ C K R e) :=
  Measurable.tsum fun n => (measurable_arrow G t m Δ n).mul
    (measurable_const.sub (Label.measurable_keep C K R n e))

theorem reject_eq (hΔ : 0 < Δ) (e : E) (ω : World N V E m) :
    reject G t Δ C K R e ω = ∑ I, if e ∈ I then select G t Δ C K R ω I else 0 := by
  have h (I : Finset E) : HasSum
      (fun n => if e ∈ I then arrow G t Δ ω n * Label.prob C K R n ω I else 0)
      (if e ∈ I then select G t Δ C K R ω I else 0) := by
    by_cases hi : e ∈ I
    · simp only [ite_eq_left hi]
      exact hasSum_select G t C K R hΔ ω I
    · simp only [ite_eq_right hi]
      exact hasSum_zero
  refine (hasSum_reject G t C K R hΔ e ω).unique ?_
  refine (hasSum_sum (s := univ) (fun I _ => h I)).congr_fun fun n => ?_
  rw [← Label.sum_mem C K R n ω e, mul_sum]
  simp only [mul_ite,mul_zero]

theorem sum_card (hΔ : 0 < Δ) (ω : World N V E m) :
    ∑ I, select G t Δ C K R ω I * (I.card : ℝ) = ∑ e, reject G t Δ C K R e ω := by
  simp_rw [reject_eq G t C K R hΔ]
  rw [sum_comm (s := univ) (t := univ) (f := fun e I =>
    if e ∈ I then select G t Δ C K R ω I else 0)]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample
end
