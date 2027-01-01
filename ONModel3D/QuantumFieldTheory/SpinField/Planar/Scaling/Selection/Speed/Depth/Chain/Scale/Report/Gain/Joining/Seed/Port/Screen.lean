module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assemble all four input estimates for the actual seed source
from a common single-generation price. The bounded loss is independent
of the trial index and does not require a long-chart polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open Filter NonGaussian Carrier
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Joining.Experiment (Family)
open Recovery.Layer.Band.Tree (combine)
open Real (exp)
variable {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family ι A ν m}
    {l : Filter ι}
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {y : Model f κ} {t : Balance.Track A ρ J b G}
    {H d ε : ℝ} {N n r R : ℕ} {v : Site}

set_option maxHeartbeats 1500000 in
theorem Window.screen (h : Window y t l N H d) (hH : 0 ≤ H) (hd : 0 < d) :
    y.Screen t l (start m N) 0 (ceiling m N H d) (d/8) := by
  have h₀ (r : ℕ) : 0 ≤ ceiling m N H d * exp (-(d/8*r)) :=
    mul_nonneg (ceiling_pos hH).le (Real.exp_pos _).le
  have h₁ (r : ℕ) : ceiling m N H d * exp (-(d/8*r)) / 4 ≤
      ceiling m N H d * exp (-(d/8*r)) := by linarith only [h₀ r]
  constructor
  · intro v r
    by_cases hr : r ≤ start m N
    · exact .of_forall fun i => short_view ((y.trial t i).shown _ _)
        ((close hH hd hr).trans (h₁ _))
    have hn : N ≤ r ∧ 6*(m+9) ≤ r := by unfold start at hr; omega
    filter_upwards [h r hn.1 (width m • v)] with i hi
    exact previous f.free (f.rows i) t (f.prices i) (y.reported i) hn.2
      (hi.mono ((far hH hd (by omega)).trans (h₁ _)))
  · intro v ℓ hℓ R hR
    simp only [pow_zero,mul_one]
    have h₈ := (start_large m N).trans hℓ
    have hu : ℓ ≤ ℓ^4 := le_self_pow₀ (by omega) (by decide)
    have hn : N ≤ 3*ℓ ∧ 6*(m+9) ≤ 3*ℓ := by unfold start at hℓ; omega
    filter_upwards [h.all hn.1 ((far hH hd (by omega)).trans (h₁ ℓ))
      (fun i => width m • (v+i)) (box (3*R+2*ℓ))] with i hi
    exact long (n := 3*R+2*ℓ) (ℓ := ℓ) (R := 8*R) (v := v) f.free (f.rows i) t (f.prices i) (y.reported i) hn.2 (by omega) hi
  · intro v ℓ hℓ R hR
    simp only [pow_zero,mul_one]
    have h₈ := (start_large m N).trans hℓ
    have hu : ℓ ≤ ℓ^4 := le_self_pow₀ (by omega) (by decide)
    have hfull := (Tilt.Field.room m h₈ (by omega : ℓ ≤ R)).full
    exact h.release (by unfold start at hℓ; omega) (far hH hd (by omega)) (by omega) (by omega)
  intro v R hR
  by_cases hr : R ≤ start m N
  · exact .of_forall fun i _ => short_pin (close hH hd hr)
  have hn : N ≤ R-1 := by unfold start at hr; omega
  have hu := le_mul_of_one_le_right (Nat.zero_le (8*R)) (width_pos m)
  exact h.release hn (far hH hd (by omega)) (by omega) (by unfold combine; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
