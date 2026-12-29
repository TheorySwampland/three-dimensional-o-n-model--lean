module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Test.Row
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.Tactic.Ring

/-! Subtracting the conditional mean preserves the chosen row space.
The conditional absolute-value inequality controls the centered error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test

open Finset MeasureTheory
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predictedRow predicted_simplex rowDistance)

variable {Ω ι : Type*} [Fintype ι] {k : ℕ}
    {M : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure[m] Ω}
    {ρ : Ω → ι → ℝ} {W : Ω → Fin k → ι → ℝ} {α : Ω → Fin k → ℝ}

theorem centered_approximation (hW : Measurable[M] W)
    (hρ : ∀ i, Integrable (fun ω => ρ ω i) μ)
    (hα : ∀ j, Integrable (fun ω => α ω j) μ)
    (hprod : ∀ j i, Integrable (fun ω => α ω j * W ω j i) μ) :
    let e (ω : Ω) := ∑ i, |(ρ ω i-predictedRow μ M ρ ω i) -
      ∑ j, (α ω j-predictedRow μ M α ω j)*W ω j i|
    Integrable e μ ∧
      (∫ ω, e ω ∂μ) ≤ 2*(∫ ω, rowDistance (ρ ω)
        (fun i => ∑ j, α ω j * W ω j i) ∂μ) := by
  let R (ω : Ω) (i : ι) := ∑ j, α ω j * W ω j i
  let E (i : ι) (ω : Ω) := ρ ω i-R ω i
  let A (i : ι) (ω : Ω) := |E i ω - μ[E i | M] ω|
  let e (ω : Ω) := ∑ i, |(ρ ω i-predictedRow μ M ρ ω i) -
    ∑ j, (α ω j-predictedRow μ M α ω j)*W ω j i|
  change Integrable e μ ∧ (∫ ω, e ω ∂μ) ≤ 2*(∫ ω, rowDistance (ρ ω) (R ω) ∂μ)
  have hR (i : ι) : Integrable (fun ω => R ω i) μ := integrable_finsetSum _ fun j _ => hprod j i
  have hE (i : ι) : Integrable (E i) μ := (hρ i).sub (hR i)
  have hA (i : ι) : Integrable (A i) μ := ((hE i).sub integrable_condExp).abs
  have hterm (j : Fin k) (i : ι) :
      μ[(fun ω => α ω j * W ω j i) | M] =ᵐ[μ] fun ω => predictedRow μ M α ω j * W ω j i := by
    have hm : Measurable[M] (fun ω => W ω j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hW)
    exact condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable (hprod j i) (hα j)
  have hcond (i : ι) : μ[(fun ω => R ω i) | M] =ᵐ[μ] fun ω =>
      ∑ j, predictedRow μ M α ω j * W ω j i := by
    have hsum : μ[(fun ω => R ω i) | M] =ᵐ[μ] fun ω =>
        ∑ j, μ[(fun ω => α ω j * W ω j i) | M] ω := by
      have hRsum : (∑ j, fun ω => α ω j * W ω j i) = fun ω => R ω i := by
        funext ω
        simp only [R,Finset.sum_apply]
      rw [← hRsum]
      filter_upwards [condExp_finsetSum (s := (univ : Finset (Fin k)))
        (f := fun j ω => α ω j * W ω j i) (fun j _ => hprod j i) M] with ω hω
      simpa only [Finset.sum_apply] using hω
    refine hsum.trans ?_
    filter_upwards [ae_all_iff.mpr (fun j => hterm j i)] with ω hw
    exact sum_congr rfl fun j _ => hw j
  have hsub (i : ι) : μ[E i | M] =ᵐ[μ] fun ω =>
      predictedRow μ M ρ ω i - μ[(fun ω => R ω i) | M] ω :=
    condExp_sub (hρ i) (hR i) M
  have heq : e =ᵐ[μ] fun ω => ∑ i, A i ω := by
    filter_upwards [ae_all_iff.mpr hcond,ae_all_iff.mpr hsub] with ω hc hs
    refine sum_congr rfl fun i _ => congrArg abs ?_
    rw [hs i,hc i]
    simp only [E,R,sub_mul,sum_sub_distrib]
    ring
  have hbound (i : ι) : (∫ ω, A i ω ∂μ) ≤ 2*(∫ ω, |E i ω| ∂μ) := by
    have hL := integral_mono (hA i) ((hE i).abs.add integrable_condExp.abs)
      (fun ω => abs_sub (E i ω) (μ[E i | M] ω))
    rw [integral_add' (hE i).abs integrable_condExp.abs] at hL
    exact (hL.trans (add_le_add le_rfl (integral_abs_condExp_le (μ := μ) (m := M) (E i)))).trans_eq
      (by ring)
  refine ⟨(integrable_finsetSum _ fun i _ => hA i).congr heq.symm,?_⟩
  calc
    _ = ∫ ω, (∑ i, A i ω) ∂μ := integral_congr_ae heq
    _ = ∑ i, ∫ ω, A i ω ∂μ := integral_finsetSum _ fun i _ => hA i
    _ ≤ ∑ i, 2*(∫ ω, |E i ω| ∂μ) := sum_le_sum fun i _ => hbound i
    _ = _ := by
      rw [← mul_sum,← integral_finsetSum _ (fun i _ => (hE i).abs)]
      rfl

theorem predicted_row_square [IsProbabilityMeasure μ] (hM : M ≤ m) (hW : Measurable[M] W)
    (hρ : ∀ᵐ ω ∂μ, ProbabilityRow (ρ ω))
    (hρm : ∀ i, AEStronglyMeasurable[m] (fun ω => ρ ω i) μ)
    (hα : ∀ j, Integrable (fun ω => α ω j) μ)
    (hprod : ∀ j i, Integrable (fun ω => α ω j * W ω j i) μ) {ε δ : ℝ}
    (hε : (∫ ω, rowDistance (ρ ω) (fun i => ∑ j, α ω j * W ω j i) ∂μ) ≤ ε)
    (hδ : ∀ f : Ω → ι → Bool, Measurable[M] f →
      (∫ ω, (∑ i, (ρ ω i-predictedRow μ M ρ ω i) * sign (f ω i))^2 ∂μ) ≤ δ^2) :
    (∫ ω, (rowDistance (ρ ω) (predictedRow μ M ρ ω))^2 ∂μ) ≤
      16*((k:ℝ)+1)^2*(δ^2+2*ε) := by
  have hρI (i : ι) : Integrable (fun ω => ρ ω i) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (hρm i) ?_
    filter_upwards [hρ] with ω hω
    rw [Real.norm_of_nonneg (hω.1 i),← hω.2]
    exact Finset.single_le_sum (fun j _ => hω.1 j) (Finset.mem_univ i)
  have hσm (i : ι) : AEStronglyMeasurable[m] (fun ω => predictedRow μ M ρ ω i) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono hM
  obtain ⟨heI,he⟩ := centered_approximation hW hρI hα hprod
  exact row_square hM hW hρ (predicted_simplex hM hρ hρm) hρm hσm
    (α := fun ω j => α ω j-predictedRow μ M α ω j)
    heI (he.trans (mul_le_mul_of_nonneg_left hε (by norm_num))) hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test
end
