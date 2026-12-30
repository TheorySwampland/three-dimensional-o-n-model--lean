module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Window

/-! Supply the logarithmic comparison intervals from
two moving chains, or from one moving chain against a fixed
stationary reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Filter MeasureTheory Reference Real
open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {b m a k M : ℕ}
    {r : Route A (Word A b)} {η κ α D c L σ B C d x J γ y v ε : ℝ} {e : A ≃ A}
    {p q : ℕ → ℤ → Letters A} {l : Filter ℕ} {w : ℕ → ℝ}

def Moving (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Route A (Word A b))
    (η κ : ℝ) (e : A ≃ A) (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ)
    (p : ℕ → ℤ → Letters A) : Prop :=
  ∀ C > (0:ℝ), ∀ L : ℝ, ∀ᶠ s in sample l w m L,
    ∀ j : ℤ, (j.natAbs:ℝ) ≤ C*(1-log s.2) → ∀ K : ℕ, (K:ℝ) ≤ C*(1-log s.2) →
      Trace.Ready ν b r η κ e K (chain p s j)

theorem moving (hp : Moving ν r η κ e l w m p) (hq : Moving ν r η κ e l w m q) :
    Access ν r η κ 1 1 e l w m p q := by
  intro _ _ _ _ _ _ C hC L
  filter_upwards [hp C hC L,hq C hC L] with s h₁ h₂ j hj K hK
  exact ⟨h₂ _ hj _ hK,Or.inl (h₁ _ hj _ hK)⟩

theorem stationary {z : ℕ → Letters A} (hq : Moving ν r η κ e l w m q)
    (hz : ∀ᶠ n in l, Trace.Fixed b r κ α D (z n) ∧ Trace.Inversion e (z n))
    (hs : ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ J > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ s in sample l w m L, Reflect.Readout.Separated (z s.1.1) ((√s.2)^σ) c J) :
    Access ν r η κ α D e l w m (fun n _ => z n) q := by
  intro σ hσ c hc J hJ C hC L
  have ht : Tendsto (fun s => s.1.1) (sample l w m L) l :=
    tendsto_comap.comp (first l w m L)
  filter_upwards [hq C hC L,ht.eventually hz,hs σ hσ c hc J hJ L]
    with s h₁ h₂ h₃ j hj K hK
  exact ⟨h₁ _ hj _ hK,Or.inr ⟨h₂.1,fun _ _ => rfl,h₂.2,h₃⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
