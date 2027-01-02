module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select the physical pair after fixing the coarse step, retaining both observations on a common finite mesh at a uniform exponential price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Surface (State)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω y : H} {f : H → ℝ}
    {s κ δ i o : ℝ} {c : ℂ}

local notation "W" => placed (planeNet G.net) s

open Loop.Time

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem result (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum κ)
    (ht : t ∈ Ioo (1:ℝ) 2) (hTarget : Target W κ c b) (ha : Select.Aligned κ t (ball c b))
    (q : Lower.Source G τ V) (hd : Cell.Dilates G) (hj : 8 ≤ j) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ᶠ L : ℝ in atTop,
      ∃ i o f, Data G y s κ t c b j L i o f (exp (D*L+E)) := by
  obtain ⟨Z,hZ,hg⟩ := Head.joint m hr hΩ hy ho ht hTarget ha
  obtain ⟨D,E,hD,hE,he⟩ := price hZ j
  have hw := (Dyadic.tends (zero_lt_one.trans ht.1)).comp tends
  refine ⟨D,E,hD,hE,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),separation hTarget.positive ht,
    tends.eventually hg,hw.eventually (hTarget.pairs q hd m.scale)] with L hL hs hm hp
  obtain ⟨i,o,p⟩ := hp
  have h₀ := refined hj L
  obtain ⟨f,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    hm _ _ p _ (range hL) hs _ (show level L + 2 ≤ j * level L by omega)
  exact ⟨i,o,f,hL,range hL,inner L,outer hL,square hL,hs,h₀,p,h₁,h₂,
    Central.increase h₃ (he L hL),Central.increase h₄ (he L hL),h₅,h₆,h₇,h₈,h₉⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
