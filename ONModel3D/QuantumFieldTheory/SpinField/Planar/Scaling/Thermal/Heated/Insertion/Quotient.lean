module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Pinned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The covariance of one fixed bond in the compact table. The series of
the bond absorbed by the vacuum has no separate bound. It cancels between
the word with the bond and the bond alone, so only corrected words enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open MeasureTheory PowerSeries Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open OrderedPhase.Longitudinal (integral_reweight integral_weight_pos)
open Dose Dose.Forest Dose.Cumulant

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K : ℕ} {t : ℝ}
    {P Q : PowerSeries ℝ}

theorem summable_mul (hp : Summable (term P t)) (hq : Summable (term Q t)) :
    Summable (term (P*Q) t) ∧ value (P*Q) t = value P t * value Q t := by
  have he (n : ℕ) : ∑ k ∈ antidiagonal n, term P t k.1 * term Q t k.2 = term (P*Q) t n := by
    rw [term,coeff_mul,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [term,term,← mem_antidiagonal.mp hk,pow_add]
    ring
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hp.norm hq.norm).of_norm
  simp only [he] at hs
  refine ⟨hs,?_⟩
  rw [value,value,value,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp.norm hq.norm]
  exact tsum_congr fun n => (he n).symm

theorem summable_sub (hp : Summable (term P t)) (hq : Summable (term Q t)) :
    Summable (term (P-Q) t) ∧ value (P-Q) t = value P t - value Q t := by
  have he : term (P-Q) t = fun n => term P t n - term Q t n := by
    funext n
    simp only [term,map_sub,mul_sub]
  exact ⟨he ▸ hp.sub hq,by rw [value,he]; exact hp.tsum_sub hq⟩

theorem summable_source (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R : ℕ)
    {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) (t : ℝ) :
    Summable (term (source ν (score ν T M R) F) t) ∧
      value (source ν (score ν T M R) F) t =
        ∫ σ, F σ * Real.exp (t * score ν T M R σ) ∂ν.toMeasure :=
  ⟨(hasSum_source ν (continuous_score ν T M R) hF t).summable,
    (hasSum_source ν (continuous_score ν T M R) hF t).tsum_eq⟩

/-- The vacuum factor common to all magnetic words. -/
def dressed (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (F : SpinConfiguration 2 → ℝ) : PowerSeries ℝ :=
  series M R (vacuum ν T M R K) * source ν (score ν T M R) F

theorem pinnedSeries_one (hR : 0 < R) (z : Fin 1 → LatticeBond) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    pinnedSeries ν T M R K z F =
      dressed ν T M R K (fun σ => thermal ν T M R (z 0) σ * F σ) +
        series M R (absorbed ν T M R K z univ) * source ν (score ν T M R) F := by
  have hu : (univ : Finset (Finset (Fin 1))) = {∅,univ} := by decide
  rw [pinnedSeries_eq hR z hF,hu,sum_pair (by decide),absorbed_empty,compl_empty,compl_univ]
  simp only [prod_empty,one_mul,Fin.prod_univ_one,dressed]

theorem table_covariance (hR : 0 < R) (z : Fin 1 → LatticeBond) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) (hd : Summable (term (dressed ν T M R K 1) t))
    (h₀ : value (dressed ν T M R K 1) t ≠ 0) (hg : Summable (term (dressed ν T M R K F) t))
    (h₁ : Summable (term (pinnedSeries ν T M R K z 1) t))
    (h₂ : Summable (term (pinnedSeries ν T M R K z F) t)) :
    let τ := (table ν T M R t).toMeasure
    let d := value (dressed ν T M R K 1) t
    (∫ σ, thermal ν T M R (z 0) σ * F σ ∂τ) - (∫ σ, thermal ν T M R (z 0) σ ∂τ) * ∫ σ, F σ ∂τ =
      value (pinnedSeries ν T M R K z F) t / d -
        value (pinnedSeries ν T M R K z 1) t / d * (value (dressed ν T M R K F) t / d) := by
  intro τ d
  let θ := thermal ν T M R (z 0)
  have hθ : Continuous θ := continuous_thermal ν T M R _
  let N (X : SpinConfiguration 2 → ℝ) := source ν (score ν T M R) X
  let n (X : SpinConfiguration 2 → ℝ) := ∫ σ, X σ * Real.exp (t * score ν T M R σ) ∂ν.toMeasure
  have hN (X : SpinConfiguration 2 → ℝ) (hX : Continuous X) :
      Summable (term (N X) t) ∧ value (N X) t = n X := summable_source ν T M R hX t
  let Y : SpinConfiguration 2 → ℝ := fun σ => θ σ * F σ
  have hY : Continuous Y := hθ.mul hF
  have hone : Continuous (1 : SpinConfiguration 2 → ℝ) := continuous_const
  have hpos : 0 < n 1 := by
    simp only [n,Pi.one_apply,one_mul]
    exact integral_weight_pos ν (continuous_const.mul (continuous_score ν T M R)).rexp
      fun _ => Real.exp_pos _
  have ht (X : SpinConfiguration 2 → ℝ) : ∫ σ, X σ ∂τ = n X / n 1 := by
    simp only [τ,table,n,Pi.one_apply,one_mul]
    exact integral_reweight ..
  have hformal : (pinnedSeries ν T M R K z F * dressed ν T M R K 1 -
      pinnedSeries ν T M R K z 1 * dressed ν T M R K F) * (N 1 * N 1) =
      (dressed ν T M R K 1 * dressed ν T M R K 1) *
        (N Y * N 1 - N θ * N F) := by
    rw [pinnedSeries_one hR z hF,pinnedSeries_one hR z hone]
    simp only [dressed,N,Y,θ,Pi.one_apply,mul_one]
    ring
  have a := summable_mul h₂ hd
  have b := summable_mul h₁ hg
  have c := summable_sub a.1 b.1
  have e := summable_mul (hN 1 hone).1 (hN 1 hone).1
  have f := summable_mul hd hd
  have g := summable_mul (hN Y hY).1 (hN 1 hone).1
  have g' := summable_mul (hN θ hθ).1 (hN F hF).1
  have i := summable_sub g.1 g'.1
  have hv := congrArg (fun P => value P t) hformal
  rw [(summable_mul c.1 e.1).2,c.2,a.2,b.2,e.2,(hN 1 hone).2,(summable_mul f.1 i.1).2,
    f.2,i.2,g.2,g'.2,(hN Y hY).2,(hN 1 hone).2,(hN θ hθ).2,(hN F hF).2] at hv
  change (∫ σ, Y σ ∂τ) - (∫ σ, θ σ ∂τ) * ∫ σ, F σ ∂τ = _
  rw [ht,ht,ht]
  have hd₀ : d ≠ 0 := h₀
  have hn₀ : n 1 ≠ 0 := hpos.ne'
  field_simp
  linear_combination -hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
