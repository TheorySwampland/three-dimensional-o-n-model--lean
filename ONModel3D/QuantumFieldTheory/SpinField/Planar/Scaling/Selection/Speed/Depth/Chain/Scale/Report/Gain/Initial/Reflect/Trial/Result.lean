module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Result.Parameters
import Mathlib.Tactic.Positivity

/-! The finite layers of a single reported law give a one-sided
comparison of the true log likelihood ratio. Only the second word
requires domination on the entire reported box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Reference (Letters Homogeneous)
open Recovery.Letter (Sensor)
local notation "Ω" => SpinConfiguration 2

/-- Local domination of the first word suffices for the canonical
potential, with an exponentially small exceptional mass. -/
theorem layers_trial {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ B : ℕ → ℝ,
    ∃ C > (0:ℝ), ∃ J : ℕ, ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L : ℕ}
      {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ),
      δ ≤ δ₀ → 1 ≤ L → Homogeneous p →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      ∀ ℓ m r n R : ℕ, 64 ≤ ℓ → 64*ℓ^4 ≤ m → r+2*m+2*ℓ ≤ n → n+m ≤ R →
      Trial p (Carrier.Tier.layers h) (3*ℓ) m r n R (C*(1+R)^J*Real.exp (-(c*ℓ))) := by
  obtain ⟨δ₀,hδ₀,hs⟩ := Trial.parameters hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' B => ?_⟩
  obtain ⟨C,hC,c,hc,hs⟩ := hs κ hκ hκ' B
  have hC' := zero_lt_one.trans_le hC
  refine ⟨512*C,by positivity,5,c,hc,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL hh hT ℓ m r n R hℓ hm hr hR
  obtain ⟨u,t,s⟩ := hs h hδ hL hh hT ℓ m r n R hℓ hm hr hR
  exact s.trial (by positivity) (Trial.trial_rate hC c ℓ R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
