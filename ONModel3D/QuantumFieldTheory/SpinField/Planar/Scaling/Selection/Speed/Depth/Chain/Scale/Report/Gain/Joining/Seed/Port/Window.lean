module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Screen
import Mathlib.Tactic.Linarith

/-! A common eventually valid control gives all finitely many
prices and the translated raw buffer. The larger window used for
containment incurs no probability charge. -/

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

theorem generated {Λ : Finset Site} {W : Type} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] :
    MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W) := by
  have : StandardBorelSpace (Pattern 2 Λ × W) :=
    @StandardBorelSpace.prod (Pattern 2 Λ) _ W _ (inferInstanceAs (StandardBorelSpace (Pattern 2 Λ)))
      (inferInstanceAs (StandardBorelSpace W))
  exact ⟨.inr inferInstance⟩

def Window (y : Model f κ) (t : Balance.Track A ρ J b G) (l : Filter ι)
    (N : ℕ) (H d : ℝ) : Prop :=
  ∀ n, N ≤ n → ∀ j : Site, ∀ᶠ i in l,
    Control (f.layout i) (f.volume t i).weight (y.L i) n j (H*exp (-(d*n)))

theorem Window.all (h : Window y t l N H d) (hn : N ≤ n)
    (he : H*exp (-(d*n)) ≤ ε) (u : Site → Site) (V : Finset Site) :
    ∀ᶠ i in l, ∀ j ∈ V, Control (f.layout i) (f.volume t i).weight (y.L i) n (u j) ε :=
  (eventually_all_finset _).mpr fun j _ => (h n hn (u j)).mono fun _ hc => hc.mono he

set_option maxHeartbeats 1000000 in
theorem Window.release (h : Window y t l N H d) (hn : N ≤ n)
    (he : H*exp (-(d*n)) ≤ ε) (h₁ : 1 ≤ n) (hr : r+n ≤ combine R m) :
    ∀ᶠ i in l, ∀ hv : Extract.Plane (f.rows i) (y.P i) v R,
      Shielded (y.P i) (y.field t hv).joint.toMeasure n r ε := by
  filter_upwards [h.all hn he (width m • v + ·) (box r),
    h (N+combine R m+2) (by omega) (width m • v)] with i hc hroom
  intro hv
  obtain ⟨_,_,g,_⟩ := hroom
  have := generated (Λ := canvas (y.L i) (combine R m)) (W := Word A (combine R m))
  exact shield f.free (f.rows i) t (f.prices i) (y.reported i) hv
    (room g (by omega)) (y.readings t i) h₁ hr hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
