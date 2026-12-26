module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Marginal

/-! Summing out the arrows gives a probability kernel on finite sets of edges. -/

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

omit [DecidableEq E] in
theorem hasSum_arrow (hΔ : 0 < Δ) (ω : World N V E m) :
    HasSum (arrow G t Δ ω) 1 := by
  have h := (Likelihood.hasSum_mass G hΔ t ω).div_const (Tilted.weight G t Δ ω)
  change HasSum (arrow G t Δ ω) (Tilted.weight G t Δ ω / Tilted.weight G t Δ ω) at h
  rwa [div_self (Tilted.weight_pos G t hΔ ω).ne'] at h

omit [DecidableEq E] in
theorem arrow_nonneg (hΔ : 0 < Δ) (ω : World N V E m) (n : Flow (Side E)) :
    0 ≤ arrow G t Δ ω n :=
  div_nonneg (Likelihood.mass_nonneg G hΔ t n ω) (Tilted.weight_pos G t hΔ ω).le

omit [DecidableEq E] in
theorem measurable_arrow (m : ℕ) (Δ : ℝ) (n : Flow (Side E)) :
    Measurable fun ω : World N V E m => arrow G t Δ ω n :=
  (Likelihood.measurable_mass G Δ t n).div (Tilted.measurable_weight G t m Δ)

variable (C K R)

theorem hasSum_select (hΔ : 0 < Δ) (ω : World N V E m) (I : Finset E) :
    HasSum (fun n => arrow G t Δ ω n * Label.prob C K R n ω I)
      (select G t Δ C K R ω I) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (arrow_nonneg G t hΔ ω n)
    (Label.prob_nonneg C K R n ω I))
    (fun n => mul_le_of_le_one_right (arrow_nonneg G t hΔ ω n) (Label.prob_le_one C K R n ω I))
    (hasSum_arrow G t hΔ ω).summable

theorem select_witness {ω : World N V E m} {I : Finset E}
    (h : select G t Δ C K R ω I ≠ 0) : ∃ n, Label.prob C K R n ω I ≠ 0 := by
  by_contra! hc
  simp [select,hc] at h

theorem plan (hΔ : 0 < Δ) (m : ℕ) :
    Reload.Plan C (select G t (m := m) Δ C K R) where
  measurable I := Measurable.tsum fun n =>
    (measurable_arrow G t m Δ n).mul (Label.measurable_prob C K R n I)
  nonneg x I := tsum_nonneg fun n => mul_nonneg (arrow_nonneg G t hΔ x n)
    (Label.prob_nonneg C K R n x I)
  total x := by
    refine (hasSum_arrow G t hΔ x).unique ?_ |>.symm
    refine (hasSum_sum (f := fun I n => arrow G t Δ x n * Label.prob C K R n x I)
      (fun I _ => hasSum_select G t C K R hΔ x I)).congr_fun fun n => ?_
    rw [← mul_sum,Label.sum_prob,mul_one]
  keep x I h := Label.keep_of_prob (select_witness G t C K R h).choose_spec

theorem select_le (hΔ : 0 < Δ) (ω : World N V E m) (I : Finset E) :
    select G t Δ C K R ω I ≤ 1 :=
  (single_le_sum (f := select G t Δ C K R ω)
    (fun J _ => (plan G t C K R hΔ m).nonneg ω J) (mem_univ I)).trans_eq
      ((plan G t C K R hΔ m).total ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample
end
