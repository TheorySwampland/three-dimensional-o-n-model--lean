module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply one generation of the shield to real-valued endpoint readings.
All charges are under the actual weighted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open scoped Classical

variable {Ω X A T Y : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {a : Ω → A}
    {g f : Ω → ℝ} {M E δ : ℝ}
variable [Fintype X] {r : Ω → X} {p : X → ℝ} {b : X → Y}

def Barrier (μ : Measure Ω) (r : Ω → X) (p : X → ℝ) (b : X → Y) (f : Ω → ℝ) (E : ℝ) :=
  ∀ g : Ω → ℝ, Reads f g → ∀ M > (0:ℝ), Test g M →
    ∑ x, p x * |(∫ ω, g ω ∂slice μ r id x) - (∫ ω, g ω ∂slice μ r b (b x))| ≤ 2*M*E

open Shield.Sweep (Census Rate Runs)

variable [IsProbabilityMeasure μ]

theorem barrier_of_runs [Fintype T] {J : T → Ω → ℝ} {K : ℕ} {D ρ θ q : ℝ}
    {ok : Finset T → Prop} (c : Census K D ρ δ ok) (hr : Rate K θ D ρ q)
    (hj : ∀ i, Bounded (J i)) (hs : ∀ S, ok S → moment μ J S ≤ q^S.card)
    (h : Display μ r p) (hc : ∀ x, 0 < p x →
      Runs c.fail J a θ (slice μ r id x) (slice μ r b (b x)))
    (ha : Reads a f) (hE : 3*δ ≤ E) : Barrier μ r p b f E := by
  have ht (x : X) (hx : 0 < p x) :
      Cross (slice μ r id x) (slice μ r b (b x)) a δ c.lists J := by
    have : IsProbabilityMeasure (slice μ r id x) := prob h id hx
    have : IsProbabilityMeasure (slice μ r b (b x)) := prob h b hx
    exact c.cross hr hj (hc x hx)
  intro g hg M hM hG
  refine (discrepancy h hj ht hM hG (fun x y he => hg x y (ha x y he))).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [c.probability hr hj hs,hE]) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
