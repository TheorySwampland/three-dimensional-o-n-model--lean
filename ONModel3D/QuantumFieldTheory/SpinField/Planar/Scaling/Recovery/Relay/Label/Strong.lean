module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Quantize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer

/-! Quantize the limiting forecast once, then lift its label indicators.
The decoded representative approximates every sufficiently fine forecast
even if the limiting forecast has atoms at the quantization thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Filter MeasureTheory Finset
open Separation.Transfer (Square)
open Scaling.Equator.Contact.Outer.Redraw (flag eventually_label_error)
open scoped Topology

variable {Ξ B : Type*} {J : MeasurableSpace Ξ} [m : MeasurableSpace Ξ]
    [Fintype B] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {F : B → Ξ → ℝ} {P : B → ℕ → Ξ → ℝ}

theorem strong_forecast_label (hJ : J ≤ m) (hF : ∀ k, Measurable[J] (F k))
    (hUnit : ∀ k, ∀ᵐ ξ ∂ρ, 0 ≤ F k ξ ∧ F k ξ ≤ 1) (hP : ∀ k, Square ρ (P k) (F k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, let L (ξ : Ξ) (k : B) := code N (F k ξ)
      Measurable[J] L ∧
      ∀ (A : ℕ → Ξ → B → Fin (N+1)),
        (∀ i, Square ρ (fun n ξ => flag i (A n ξ)) (fun ξ => flag i (L ξ))) →
        ∀ᶠ n : ℕ in atTop, (∑ k, ∫ ξ, |P k n ξ - decode N (A n ξ k)| ∂ρ) ≤ ε := by
  classical
  let t := ε / (Fintype.card B + 1)
  have hcard : 0 < (Fintype.card B:ℝ) + 1 := by positivity
  have ht : 0 < t := div_pos hε hcard
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  have hN' : 0 < (N:ℝ) := (div_pos one_pos ht).trans hN
  have hsmall : 1/(N:ℝ) < t := (div_lt_iff₀ hN').mpr (by
    have h := (div_lt_iff₀ ht).mp hN
    simpa only [mul_comm] using h)
  let L (ξ : Ξ) (k : B) := code N (F k ξ)
  have hL : Measurable[J] L :=
    @Measurable.of_eval Ξ B (fun _ => Fin (N+1)) J _ _ fun k => (measurable_code N).comp (hF k)
  refine ⟨N,hL,fun A hA => ?_⟩
  have hv (i : Unit) : Square ρ (fun _ _ => flag i ()) (fun _ => flag i ()) := by
    refine ⟨memLp_const _,fun _ => memLp_const _,?_⟩
    simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have happrox (k : B) : ∀ᶠ n : ℕ in atTop,
      (∫ ξ, |P k n ξ - decode N (A n ξ k)| ∂ρ) < t := by
    let G (ij : (B → Fin (N+1)) × Unit) := decode N (ij.1 k)
    have hm : Measurable (fun ξ => F k ξ - G (L ξ,())) :=
      ((hF k).mono hJ le_rfl).sub
        ((measurable_of_countable (decode N)).comp ((measurable_pi_apply k).comp (hL.mono hJ le_rfl)))
    have he : ∀ᵐ ξ ∂ρ, |F k ξ - G (L ξ,())| ≤ 1/(N:ℝ) :=
      (hUnit k).mono fun _ h => code_error (Nat.cast_pos.mp hN') h
    have hi := integrable_bound (μ := ρ) hm he
    have hp : (∫ ξ, |F k ξ - G (L ξ,())| ∂ρ) < t :=
      ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) he).trans_eq
        (by rw [integral_const,probReal_univ,one_smul])).trans_lt hsmall
    exact eventually_label_error (hP k) hA hv G hi hp
  filter_upwards [eventually_all.mpr happrox] with n hn
  calc
    _ ≤ ∑ _k : B, t := sum_le_sum fun k _ => (hn k).le
    _ = (Fintype.card B:ℝ) * t := by simp
    _ ≤ ε := by
      have he : ((Fintype.card B:ℝ) + 1) * t = ε := by
        rw [mul_comm]
        exact (div_mul_cancel₀ ε hcard.ne')
      linarith only [he,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
