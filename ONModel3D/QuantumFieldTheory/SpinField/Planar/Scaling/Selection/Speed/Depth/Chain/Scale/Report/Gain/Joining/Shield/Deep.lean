module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Renew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Deep

/-! Supply the recording estimate for finite ports.
Local renewals share one survey. The first crossing can be tested
against each permitted pair of endpoint observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open MeasureTheory
open Frontier (Layout Survey Batch Display Sparse Step Bounded slice)
open Sweep (Census Rate Runs)
open scoped Classical

variable {T Ω X : Type} [Fintype T] [Fintype X] [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {L : Layout T} {Z : Survey T Ω} {r : Ω → X} {p : X → ℝ}
    {K V b n m : ℕ} {D ρ δ θ q ε C B E : ℝ} {P : Ports X} {i : Site}

theorem deep (c : Census K D ρ δ (Batch L b))
    (hr : Rate K θ D ρ q) (hE : 6*δ ≤ E)
    (h₀ : Frontier.Reserve L μ ν q C V) (hd : Frontier.Deep Z L μ ν ε q)
    (hj : ∀ j, Bounded (Z.hit j)) (ha : Sparse Z L μ ν ε q)
    (hs : ∀ j, L.level j ≤ L.last → Step Z L μ ν ε q B j)
    (hp : Display μ r p)
    (hc : ∀ {A Y W : Type} [Fintype A] (f : X → Y) (a : X → A) (g : Y → W),
      P.Test (Trace.window m i) (Trace.window n i) f a g →
      ∀ x, 0 < p x → Runs c.fail Z.hit (a ∘ r) θ
        (slice μ r f (f x)) (slice μ r (g ∘ f) (g (f x)))) :
    Joining.Deep p P i m n E := by
  intro A Y W _ f a g ht
  exact (c.price hr hj (fun _ hb => Frontier.sparse_hits h₀ hd hj ha hs hb)
    hp (hc f a g ht)).trans hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
