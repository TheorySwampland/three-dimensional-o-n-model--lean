module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Laws
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Coarsen

/-! The same forecast under an auxiliary law transfers between exact
and digitized conditioning with four times the law error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory

variable {Ω I : Type*} {L L' D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Ω → I} {p F : I → Ω → ℝ} {d : ℝ}

theorem auxiliary_conditioning (hD : D ≤ m) (hLD : L ≤ D) (hLL : L' ≤ L) (hg : Measurable[D] g)
    (hp : ∀ i, Measurable[L'] (p i)) (h₀ : ∀ i ω, 0 ≤ p i ω) (h₁ : ∀ ω, ∑ i, p i ω = 1)
    (htrial : ∀ i (f : Ω → ℝ), Measurable[L] f → (∀ ω, |f ω| ≤ 1) →
      (∫ ω, f ω * mark g i ω ∂ν) = ∫ ω, f ω * p i ω ∂ν)
    (hlaw : ∀ f : Ω → ℝ, Measurable[D] f → (∀ ω, |f ω| ≤ 1) →
      |(∫ ω, f ω ∂μ) - ∫ ω, f ω ∂ν| ≤ d)
    (hF : ∀ i, Measurable (F i)) (hFb : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) :
    |(∫ ω, centered (m := m) μ L' (F (g ω)) ω ∂μ) -
      ∫ ω, centered (m := m) μ L (F (g ω)) ω ∂μ| ≤ 4*d := by
  have hL := hLD.trans hD
  have ha := forecast_law_distance hD hLD hg (fun i => (hp i).mono hLL le_rfl) h₀ h₁ htrial hlaw
  have hb := forecast_law_distance hD (hLL.trans hLD) hg hp h₀ h₁
    (fun i f hf => htrial i f (hf.mono hLL le_rfl)) hlaw
  refine (conditioning_change hL (hLL.trans hL) (hg.mono hD le_rfl) hF hFb).trans ?_
  have hpk (i : I) : Integrable (p i) μ := integrable_bound (C := 1) ((hp i).mono (hLL.trans hL) le_rfl)
    (.of_forall fun ω => by
      rw [abs_of_nonneg (h₀ i ω),← h₁ ω]
      exact single_le_sum (fun j _ => h₀ j ω) (mem_univ i))
  have hc (T : MeasurableSpace Ω) (i : I) : Integrable (forecast (m := m) μ T g i) μ := integrable_condExp
  have hd (i : I) :
      (∫ ω, |forecast (m := m) μ L g i ω - forecast (m := m) μ L' g i ω| ∂μ) ≤
        (∫ ω, |forecast (m := m) μ L g i ω - p i ω| ∂μ) +
        ∫ ω, |forecast (m := m) μ L' g i ω - p i ω| ∂μ := by
    have h₁i : Integrable (fun ω => |forecast (m := m) μ L g i ω - p i ω|) μ :=
      ((hc L i).sub (hpk i)).abs
    have h₂i : Integrable (fun ω => |forecast (m := m) μ L' g i ω - p i ω|) μ :=
      ((hc L' i).sub (hpk i)).abs
    rw [← integral_add h₁i h₂i]
    apply integral_mono ((hc L i).sub (hc L' i)).abs (h₁i.add h₂i)
    intro ω
    change |forecast (m := m) μ L g i ω - forecast (m := m) μ L' g i ω| ≤ _ + _
    simpa only [abs_sub_comm (p i ω) (forecast (m := m) μ L' g i ω)] using
      abs_sub_le (forecast (m := m) μ L g i ω) (p i ω) (forecast (m := m) μ L' g i ω)
  have ht := sum_le_sum fun i (_ : i ∈ univ) => hd i
  rw [sum_add_distrib] at ht
  linarith only [ha,hb,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
