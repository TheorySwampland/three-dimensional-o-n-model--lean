module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Test.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Error

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Error
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Single sign tests of a conditional probability row control its
square error under an integrable finite rank approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test

open Finset MeasureTheory
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow rowDistance rowDistance_bound)

variable {Ω ι : Type*} [Fintype ι] {k : ℕ}

private theorem sign_abs (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

private theorem test_abs_le (d : ι → ℝ) (f : ι → Bool) :
    |∑ i, d i * sign (f i)| ≤ ∑ i, |d i| := by
  simpa only [abs_mul,sign_abs,mul_one] using
    Finset.abs_sum_le_sum_abs (fun i => d i * sign (f i)) univ

private theorem approximate (W : Fin k → ι → ℝ) {f : Fin k → ι → Bool}
    (hf : Dominates W f) (a : Fin k → ℝ) (d : ι → ℝ) :
    ∑ i, |d i| ≤ (∑ j, |∑ i, d i * sign (f j i)|) +
      ((k:ℝ)+1) * ∑ i, |d i - ∑ j, a j * W j i| := by
  let v (i : ι) := ∑ j, a j * W j i
  let e := ∑ i, |d i-v i|
  have h (j : Fin k) : |∑ i, v i * sign (f j i)| ≤ |∑ i, d i * sign (f j i)| + e := by
    have he : (∑ i, v i * sign (f j i)) =
        (∑ i, d i * sign (f j i)) - ∑ i, (d i-v i) * sign (f j i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [he]
    exact (abs_sub ..).trans (add_le_add le_rfl (test_abs_le (fun i => d i-v i) (f j)))
  have hs : (∑ j, |∑ i, v i * sign (f j i)|) ≤
      (∑ j, |∑ i, d i * sign (f j i)|) + (k:ℝ)*e := by
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin k))) => h j)
  calc
    _ ≤ (∑ i, |v i|) + e := by
      dsimp only [e]
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      simpa only [show v i + (d i-v i) = d i by ring] using abs_add_le (v i) (d i-v i)
    _ ≤ ((∑ j, |∑ i, d i * sign (f j i)|) + (k:ℝ)*e) + e :=
      add_le_add ((hf a).trans hs) le_rfl
    _ = _ := by change _ = (∑ j, |∑ i, d i * sign (f j i)|) + ((k:ℝ)+1)*e; ring

variable [m : MeasurableSpace Ω] {M : MeasurableSpace Ω} {μ : Measure[m] Ω} [IsProbabilityMeasure μ]
    {ρ σ : Ω → ι → ℝ} {W : Ω → Fin k → ι → ℝ} {α : Ω → Fin k → ℝ} {ε δ : ℝ}

theorem row_square (hM : M ≤ m) (hW : Measurable[M] W)
    (hρ : ∀ᵐ ω ∂μ, ProbabilityRow (ρ ω)) (hσ : ∀ᵐ ω ∂μ, ProbabilityRow (σ ω))
    (hρm : ∀ i, AEStronglyMeasurable[m] (fun ω => ρ ω i) μ)
    (hσm : ∀ i, AEStronglyMeasurable[m] (fun ω => σ ω i) μ)
    (hI : Integrable (fun ω => ∑ i, |(ρ ω i-σ ω i) - ∑ j, α ω j * W ω j i|) μ)
    (hε : (∫ ω, (∑ i, |(ρ ω i-σ ω i) - ∑ j, α ω j * W ω j i|) ∂μ) ≤ ε)
    (hδ : ∀ f : Ω → ι → Bool, Measurable[M] f →
      (∫ ω, (∑ i, (ρ ω i-σ ω i) * sign (f ω i))^2 ∂μ) ≤ δ^2) :
    (∫ ω, (rowDistance (ρ ω) (σ ω))^2 ∂μ) ≤ 16*((k:ℝ)+1)^2*(δ^2+ε) := by
  obtain ⟨sel,hsel,hvalid⟩ := exists_measurable_test (k := k) (ι := ι)
  let Δ (ω : Ω) (i : ι) := ρ ω i-σ ω i
  let d (ω : Ω) := rowDistance (ρ ω) (σ ω)
  let e (ω : Ω) := ∑ i, |Δ ω i - ∑ j, α ω j * W ω j i|
  let f (j : Fin k) (ω : Ω) := sel (W ω) j
  let Y (j : Fin k) (ω : Ω) := ∑ i, Δ ω i * sign (f j ω i)
  have hf (j) : Measurable[M] (f j) := (measurable_pi_apply j).comp (hsel.comp hW)
  have hΔ (i) : AEStronglyMeasurable[m] (fun ω => Δ ω i) μ := (hρm i).sub (hσm i)
  have hd : AEStronglyMeasurable[m] d μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => by
      simpa only [Real.norm_eq_abs] using (hΔ i).norm
  have hY (j) : AEStronglyMeasurable[m] (Y j) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => by
      have hm₀ : Measurable[M] (fun ω => f j ω i) := (measurable_pi_apply i).comp (hf j)
      have hm₁ : Measurable[m] (fun ω => f j ω i) := hm₀.mono hM le_rfl
      have hm : Measurable[m] (fun ω => sign (f j ω i)) := (measurable_of_countable sign).comp hm₁
      have hj : AEStronglyMeasurable[m] (fun ω => sign (f j ω i)) μ := hm.aestronglyMeasurable
      exact (hΔ i).mul hj
  have hd₀ (ω) : 0 ≤ d ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he₀ (ω) : 0 ≤ e ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd₂ : ∀ᵐ ω ∂μ, d ω ≤ 2 := by
    filter_upwards [hρ,hσ] with ω h₁ h₂
    exact rowDistance_bound h₁ h₂
  have hdI : Integrable (fun ω => d ω ^ 2) μ := by
    refine Integrable.mono' (integrable_const (4:ℝ)) (hd.pow 2) ?_
    filter_upwards [hd₂] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hd₀ ω) hω 2).trans_eq (by norm_num)
  have hYI (j) : Integrable (fun ω => Y j ω^2) μ := by
    refine Integrable.mono' (integrable_const (4:ℝ)) ((hY j).pow 2) ?_
    filter_upwards [hd₂] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((test_abs_le (Δ ω) (f j ω)).trans hω) 2).trans_eq
      (by norm_num)
  have hpoint : ∀ᵐ ω ∂μ, d ω^2 ≤ (k:ℝ)*(∑ j, Y j ω^2) + 4*((k:ℝ)+1)*e ω := by
    filter_upwards [hd₂] with ω hω
    let X := ∑ j, |Y j ω|
    have h : d ω ≤ X + ((k:ℝ)+1)*e ω := approximate (W ω) (hvalid (W ω)) (α ω) (Δ ω)
    have h₁ := mul_le_mul_of_nonneg_left h (hd₀ ω)
    have h₂ := mul_le_mul_of_nonneg_right hω (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (he₀ ω))
    have hX : d ω^2 ≤ X^2 + 4*((k:ℝ)+1)*e ω := by
      nlinarith only [h₁,h₂,sq_nonneg (d ω-X)]
    have hC : X^2 ≤ (k:ℝ)*(∑ j, Y j ω^2) := by
      simpa only [X,card_univ,Fintype.card_fin,sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun j => |Y j ω|))
    exact hX.trans (add_le_add hC le_rfl)
  have hsumI : Integrable (fun ω => ∑ j, Y j ω^2) μ :=
    integrable_finsetSum _ fun j _ => hYI j
  have hIneq := integral_mono_ae hdI ((hsumI.const_mul (k:ℝ)).add (hI.const_mul (4*((k:ℝ)+1)))) hpoint
  rw [integral_add' (hsumI.const_mul (k:ℝ)) (hI.const_mul (4*((k:ℝ)+1))),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun j _ => hYI j)] at hIneq
  have hδ' : (∑ j, ∫ ω, Y j ω^2 ∂μ) ≤ (k:ℝ)*δ^2 := by
    exact (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin k))) => hδ (f j) (hf j)).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  have hε₀ : 0 ≤ ε := (integral_nonneg he₀).trans hε
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hk₁ : (k:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_right zero_le_one
  have hkk : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by nlinarith only [sq_nonneg (k:ℝ),hk]
  calc
    _ ≤ (k:ℝ)*((k:ℝ)*δ^2) + 4*((k:ℝ)+1)*ε :=
      hIneq.trans (add_le_add (mul_le_mul_of_nonneg_left hδ' hk) (mul_le_mul_of_nonneg_left hε (by positivity)))
    _ ≤ ((k:ℝ)+1)^2*δ^2 + 4*(((k:ℝ)+1)^2*ε) := by
      rw [← mul_assoc,← sq,mul_assoc (4:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk₁ 2) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkk hε₀) (by norm_num : (0:ℝ) ≤ 4))
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ((k:ℝ)+1)) (sq_nonneg δ),
      mul_nonneg (sq_nonneg ((k:ℝ)+1)) hε₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test
end
