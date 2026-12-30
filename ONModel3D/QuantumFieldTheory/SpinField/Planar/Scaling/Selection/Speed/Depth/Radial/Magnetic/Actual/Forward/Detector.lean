module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sensor used to calibrate the recurrence evaluates the
canonical potential directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward

open Finset MeasureTheory Reference Meet.Green
open Meet.Reading (Hilbert positive)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Interior (Interval)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {o N s T k a b m L₀ : ℕ} {U : Channel (width m) A} {κ η ε δ ω d C : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (hs : N ≤ s) (D : Detector A X) (hN : D.sites ⊆ box N)

def detector (o j : ℕ) : Hilbert (q (o+j)) →ₗ[ℝ] X :=
  (Sensor.vector hc hκ (fun i => hq (o+i)) hs D hN j).comp
    (Sensor.layers (positive (hq (o+j)) hκ))

omit [Nonempty A] in
theorem calibrated {I : Type} [Fintype I]
    {L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j)}
    {S : ℤ → Pin.Source X (I → ℝ) o →L[ℝ] I → ℝ}
    (hT : T ≤ o) (h : ∀ f : Pin.Source X (I → ℝ) o,
      Sensor.response o (Sensor.row hc hκ hq hs D hN o T L) (fun j => S j f) = f.1) :
    Calibrated o T (detector hc hκ hq hs D hN o) L S := by
  intro f
  refine Eq.trans ?_ (h f)
  rw [Sensor.response_eq _ _ _ _ _ _ _ _ _ hT,read]
  refine sum_congr rfl fun j _ => ?_
  rw [detector,LinearMap.comp_apply,Source.response,map_sum]
  exact congrArg (Sensor.vector hc hκ (fun i => hq (o+i)) hs D hN j)
    (sum_congr rfl fun i _ => Sensor.expand _ _ _)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : ℕ → Letters A}

theorem detector_decay (hk : 1 ≤ k) (hd : 0 < d)
    (h : Sensor.Estimate ν η L₀ k m ω (d/2) C)
    (I : Interval ν hc κ ε L₀ T b a δ p (fun i => q (o+i)))
    (hu : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η)
    (hn : 2*N ≤ s) (hT : T ≤ s) (hs' : 4 ≤ s) (hh : ∀ j, Homogeneous (q j)) :
    decay (q := q) o T (detector hc hκ hq hs D hN o) k d ω
      (C*(1+(N:ℝ))^4*Source.factor d*Sensor.weight D hN) := by
  intro j hj Y R hY
  have h₁ := hY.canonical (positive (hq (o+j)) hκ) hk hd
  refine (Sensor.Estimate.vector_bound D hN h hc hκ I hs hu hm hε hj hn (by omega)
    hs' (hh (o+j)) h₁).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward
end
