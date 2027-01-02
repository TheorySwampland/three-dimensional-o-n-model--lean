module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One pair and one finite mesh give both full-space observations and uniformly small corrections to the two physical vacuum rows. -/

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

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Cap.Reservoir (Charts)
open scoped InnerProductSpace

variable {K : Submodule ℂ H} {U : Motion H} {q₀ ε : ℝ}

local notation "E₀" => ball c b
local notation "T₀" => Window.ring c i o
local notation "B₁" => W (ball c (b/radius L))

open Loop.Time
variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]
    {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem accurate (g : Charts W G.vacuum U K q₀) (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum κ)
    (ht : t ∈ Ioo (1:ℝ) 2) (hTarget : Target W κ c b) (ha : Select.Aligned κ t E₀)
    (q : Lower.Source G τ V) (hd : Cell.Dilates G) :
    ∃ j : ℕ, 8 ≤ j ∧ ∃ D E A : ℝ, 0 < D ∧ 0 < E ∧ 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∃ i o f, Accurate G y s κ t c b j L i o f (exp (D*L+E)) K (A*(1/2:ℝ)^level L) := by
  obtain ⟨j,hj,A,hA,hg⟩ := estimates g m hr hy ho ht hTarget ha
  obtain ⟨D,E,hD,hE,hw⟩ := result m hr g.vacuum hy ho ht hTarget ha q hd hj
  refine ⟨j,hj,D,E,A*‖Scalar.center G.vacuum U‖,hD,hE,by positivity,?_⟩
  filter_upwards [hw,hg] with L hL he
  obtain ⟨i,o,f,h⟩ := hL
  refine ⟨i,o,f,?_⟩
  rw [mul_right_comm A]
  exact corrected h g.vacuum (exp_pos _).le (he _ _ _ _ h) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
