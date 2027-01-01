module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Window
import Mathlib.Tactic.Positivity

/-! Fix the numerical decay from the elementary palette first.
The actual radius of a trial appears only after these constants
have been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Filter NonGaussian Carrier
open Recovery.Letter (Word)
local notation "Ω" => SpinConfiguration 2
open UniqueCFT.Report (Law)
open Shield.Lattice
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

theorem expenses {R k M : ℕ} {α δ β : ℝ} (c : Choice R k M α δ β) :
    ∃ N : ℕ, ∃ H > (0:ℝ), ∃ d > (0:ℝ), ∀ n : ℕ, N ≤ n →
      512*Lattice.span R k M ≤ n ∧
      Projection.costAt (decay R k M) (coefficient α) n ≤ H*exp (-(d*n)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (512*Lattice.span R k M)
  obtain ⟨V,hV,hv⟩ := power_decay 3 c.decay_pos
  refine ⟨N,coefficient α*V,mul_pos c.coefficient_pos hV,decay R k M/2,
    half_pos c.decay_pos,fun n hn => ⟨hN.trans (Nat.cast_le.mpr hn),?_⟩⟩
  simpa only [Projection.costAt,mul_assoc] using
    mul_le_mul_of_nonneg_left (hv n (Nat.cast_nonneg _)) c.coefficient_pos.le

theorem window {R k : ℕ} {α δ β : ℝ} {s : List (History.Stage (Word A m × U))}
    (c : Choice R (ranks s.length R) k α δ β)
    (hc : History.Disclosure (b ∘ Prod.snd) s)
    (ht : ∀ n : ℕ, N ≤ n → 512*Lattice.span R (ranks s.length R) k ≤ n ∧
      Projection.costAt (decay R (ranks s.length R) k) (coefficient α) n ≤ H*exp (-(d*n)))
    (hh : ∀ n, N ≤ n → ∀ j, ∀ᶠ i in l, ∃ σ, ∃ g : Scene (f.layout i) (y.L i) 0 n R (Shield.Lattice.axis 1 j) σ,
      Layer.Sensor.Reads σ (f.rows i) ∧ Products k g b s (f.volume t i).weight (f.volume t i).base δ) :
    Port.Window y t l N H d := by
  intro n hn j
  filter_upwards [hh n hn j] with i hi
  obtain ⟨σ,g,hs,hp⟩ := hi
  have := Port.generated (Λ := (f.layout i).region) (W := (f.layout i).State A U)
  exact (buffer (f.rows i) t (f.prices i) f.free c g hs hc (ht n hn).1 hp).mono (ht n hn).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
