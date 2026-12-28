module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
import Mathlib.Tactic.Positivity

/-! Transfer the continuum exterior cost to noisy magnetic windows with a fixed budget and output dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit

open Critical Critical.Interaction Filter MeasureTheory
open Stress.Fixed
open Recovery.Cell (Row)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction
open Stress.Fixed.Construction.Displacement.Report
open Recovery.Prediction (row measurable_row)
open Recovery.Block.Prediction (Sample)

variable {Q : FieldLaw 2} {F : Bond.Test} {r B : ℝ}
variable {ν : State} {S : LatticeFamily} {f : RealTest} {a : ℕ → Spacing} {d : ℝ}
variable {U : Set (Point 2)} {C : ℝ} {noise : ProbabilityMeasure ℝ}

theorem bound_of_noise (hS : IsRawField S) (ha : Tendsto a atTop atBot)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hs : Recovery.Block.Smooth.Net {x | r < radius x} ν S (probeUnit ν S f))
    (hU : IsCompact U) (hu : U ⊆ {x | r < radius x}) (hc : Cost (probe Q F) r B)
    (hn : noise.toMeasure ≪ volume) (m : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ W : Sample U (a i) (probeUnit ν S f (a i)) C m,
      ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        let G := W.value noise q
        2 * (∫ σ, sample ν hS f (a i) F σ * G σ ∂ν.toMeasure) -
          (∫ σ, G σ * G σ ∂ν.toMeasure) ≤ B + d := by
  let z := probeUnit ν S f
  obtain ⟨b, hb⟩ := Recovery.Block.generates {x | r < radius x} Q
  obtain ⟨e, he, hcmp⟩ := Recovery.Prediction.compare hn m
    (by positivity : 0 < d / 2 / (2 * ‖F‖ + 2))
  obtain ⟨j, hj⟩ := (Recovery.Block.Prediction.window hS ha h hb hs hU hu hC he).exists
  filter_upwards [uniform hS h hb hc j (half_pos hd), hj] with i hrow hi W q hq
  choose g hg using fun k => hi W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let A (x : Row j) (k : Fin m) := g k x
  let u := Gap.Report.smooth noise q ∘ A
  have hu' (x : Row j) : |u x| ≤ 1 := (Gap.Report.smooth_test noise hq).2 (A x)
  have hm : Measurable (A ∘ row b j S z (a i)) :=
    (measurable_of_finite A).comp (measurable_row hS b j z _)
  have hx := sample_test ν hS f (a i) F
  have hw := W.test (noise := noise) hq
  dsimp only
  rw [← score_eq ν.toMeasure hx hw]
  exact perturb ν.toMeasure (norm_nonneg _) hx hw (response_test hS b z (a i) u hu')
    (hcmp ν.toMeasure W.continuous.measurable hm hg q hq) (hrow u hu')

theorem bound (hS : IsRawField S) (ha : Tendsto a atTop atBot)
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hs : Recovery.Block.Smooth.Net {x | r < radius x} ν S (probeUnit ν S f))
    (hU : IsCompact U) (hu : U ⊆ {x | r < radius x}) (hc : Cost (probe Q F) r B)
    (m : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ W : Sample U (a i) (probeUnit ν S f (a i)) C m,
      ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        let G := W.value White.noise q
        2 * (∫ σ, sample ν hS f (a i) F σ * G σ ∂ν.toMeasure) -
          (∫ σ, G σ * G σ ∂ν.toMeasure) ≤ B + d :=
  bound_of_noise hS ha h hs hU hu hc White.noise_ac m hC hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Limit
end
