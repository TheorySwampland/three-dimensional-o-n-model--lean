module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Sides

/-! The local comparison schedule applies to both physical observations. On the commutant the modular time is reversed. -/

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
local notation "B₂" => VonNeumannAlgebra.commutant (W (ball c (b*radius L)))

theorem Data.rearDual (h : Data G y s κ t c b j L i o f P) :
    Cyclic (B₂).commutant G.vacuum := by
  rw [VonNeumannAlgebra.commutant_commutant]
  exact h.small

theorem Data.reduces (h : Data G y s κ t c b j L i o f P)
    (g : Charts W G.vacuum U K q₀) :
    Nest.Reduces h.large h.largeDual K ∧ Nest.Reduces h.smallDual h.rearDual K := by
  have hb := h.pair.target.positive
  have hr := h.range.1
  refine ⟨Nest.reduces g c (div_pos hb hr) _ _,?_⟩
  intro v x hx
  change UniqueCFT.Modular.motion (UniqueCFT.Modular.standard h.smallDual h.rearDual) v x ∈ K
  rw [UniqueCFT.Modular.standard_commutant h.small h.smallDual h.rearDual,
    UniqueCFT.Modular.motion_complement]
  exact Nest.reduces g c (mul_pos hb hr) h.small h.smallDual (-v) x hx

def Estimates (h : Data G y s κ t c b j L i o f P) (U : Motion H)
    (K : Submodule ℂ H) (ε : ℝ) : Prop :=
  let H₀ := fun x => Window.mass W G.vacuum κ (step t) E₀ T₀ x - f x
  Signal.Estimate h.large h.largeDual U K H₀ ε ∧
    Signal.Estimate h.smallDual h.rearDual U K H₀ ε

theorem estimates [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]
    (g : Charts W G.vacuum U K q₀) (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum κ)
    (ht : t ∈ Ioo (1:ℝ) 2) (hTarget : Target W κ c b) (ha : Select.Aligned κ t E₀) :
    ∃ j : ℕ, 8 ≤ j ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ i o f P,
      ∀ h : Data G y s κ t c b j L i o f P, Estimates h U K (A*(1/2:ℝ)^level L) := by
  have hd := (Read.Dyadic.detects m.net m.circles hr).placed m.scale
  obtain ⟨j,hj,A,hA,hg⟩ := Accuracy.result g hd m hy ho (zero_lt_one.trans ht.1) hTarget ha
  refine ⟨j,hj,A,hA,?_⟩
  filter_upwards [tends.eventually hg] with L hL i o f P h
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h.room m
  obtain ⟨hk,hk'⟩ := h.reduces g
  exact ⟨hL i o h.pair h₁.inside h₂ h.large h.largeDual (g.motion _) hk f h.frontFace,
    hL i o h.pair h₃.inside h₄ h.smallDual h.rearDual (dual (g.motion _)) hk' f h.rearFace⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
