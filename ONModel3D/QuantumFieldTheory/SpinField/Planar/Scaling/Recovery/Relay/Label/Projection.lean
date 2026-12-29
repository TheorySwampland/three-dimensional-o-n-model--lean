module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.JointRead

/-! A density readable on the coarser field controls every finite
remote forecast through one approximation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory
open Recovery.Block.Compact (Joint Represents)

variable {Ω I : Type} {L L' B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K H : Ω × Ω → ℝ}
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] {g : Ω → I}

theorem joint_projection_bound (hL : L ≤ m) (hLL : L' ≤ L) (hB : B ≤ m)
    (hK : Joint μ L B K) (hH : Joint μ L' B H) {F : Ω × Ω → ℝ}
    (hFm : Measurable[L'.prod B] F) (hF : Integrable F (μ.prod μ)) :
    (∫ q, |K q - H q| ∂μ.prod μ) ≤ 2 * ∫ q, |K q - F q| ∂μ.prod μ := by
  let P := L'.prod B
  let ρ := μ.prod μ
  have hP : P ≤ m.prod m := MeasurableSpace.prod_mono (hLL.trans hL) hB
  have hRep : Represents μ L' B K := fun f hf hb =>
    hK.test f (hf.mono (MeasurableSpace.prod_mono hLL le_rfl) le_rfl) hb
  have hHr : H =ᵐ[ρ] (ρ[K | P]) := hH.project (hLL.trans hL) hB hK.integrable hRep
  have hDiff := condExp_sub (μ := ρ) hK.integrable hF P
  rw [condExp_of_stronglyMeasurable hP hFm.stronglyMeasurable hF] at hDiff
  have h₁ : (∫ q, |H q - F q| ∂ρ) ≤ ∫ q, |K q - F q| ∂ρ := by
    calc
      _ = ∫ q, |(ρ[K-F | P]) q| ∂ρ := by
        apply integral_congr_ae
        filter_upwards [hHr,hDiff] with q hq hq'
        rw [hq,hq',Pi.sub_apply]
      _ ≤ _ := integral_abs_condExp_le (μ := ρ) (m := P) (K-F)
  have ht (q : Ω × Ω) : |K q - H q| ≤ |K q - F q| + |H q - F q| := by
    simpa only [abs_sub_comm (F q) (H q)] using abs_sub_le (K q) (F q) (H q)
  have hi : Integrable (fun q => |K q - F q|) ρ := (hK.integrable.sub hF).abs
  have hj : Integrable (fun q => |H q - F q|) ρ := (hH.integrable.sub hF).abs
  calc
    _ ≤ ∫ q, |K q - F q| + |H q - F q| ∂ρ :=
      integral_mono (hK.integrable.sub hH.integrable).abs (hi.add hj) ht
    _ ≤ _ := by rw [integral_add hi hj,two_mul]; exact add_le_add le_rfl h₁

theorem remote_reading_bound (hL : L ≤ m) (hLL : L' ≤ L) (hB : B ≤ m)
    (hK : Joint μ L B K) (hg : Measurable[B] g) {F : Ω × Ω → ℝ}
    (hFm : Measurable[L'.prod B] F) (hF : Integrable F (μ.prod μ)) :
    (∑ i, ∫ ω, |forecast (m := m) μ L g i ω - forecast (m := m) μ L' g i ω| ∂μ) ≤
      2 * ∫ q, |K q - F q| ∂μ.prod μ := by
  have hRep : Represents μ L' B K := fun f hf hb =>
    hK.test f (hf.mono (MeasurableSpace.prod_mono hLL le_rfl) le_rfl) hb
  obtain ⟨H,hH⟩ := hRep.exists_joint (hLL.trans hL) hB hK.integrable hK.nonneg
  exact (joint_forecast_distance hL (hLL.trans hL) hB hK hH hg).trans
    (joint_projection_bound hL hLL hB hK hH hFm hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
