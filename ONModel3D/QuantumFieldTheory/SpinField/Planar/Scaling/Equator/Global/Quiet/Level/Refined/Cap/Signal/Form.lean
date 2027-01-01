module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Weight
import Mathlib.Tactic.Positivity

/-! A single self-adjoint sequence reads the entire form
on every matched state in the magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Filter Metric
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Cap.Window (Atoms Measurement read edge Plan Series ring)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {G : Ground H} {U : Motion H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H} {E T : Set ℂ}
    {q κ t s r b δ i o : ℝ} {c : ℂ} {N : ℕ} {d : ℕ → ℝ}

open Cap.Reservoir (Charts)
open Cap.Local (Ladder)
open UniqueCFT.Entropy.PulseWord.Algebra (Apart Approximable vacuum)
local notation "P" => placed (planeNet G.net) s
local notation "T₀" => ring c i o
local notation "E₀" => ball c b

variable [TopologicalSpace.SeparableSpace H] {X Y Z A : VonNeumannAlgebra H}

theorem form [K.HasOrthogonalProjection] (f : Charts P G.vacuum U K q) (a : Window.Room P T₀ B)
    (u : Cyclic B G.vacuum) (v : Cyclic B.commutant G.vacuum)
    (hb : conjugate U B = B) (g : Read.Dyadic.Detects P G.vacuum)
    (m : State G x s) (hx : ‖x‖ = 1) (ho : Reading.Ordinary P x G.vacuum κ)
    (j : Pair P κ c b δ i o) (ht : 0 < t) (h : Select.Aligned κ t E₀)
    (l : Ladder X Y Z G.vacuum) (p : Belt.Paid G.vacuum X Y Z) (hl : Z ≤ B)
    (hi : P ∅ ≤ X) (he : Apart (P ∅) Y) (k : Rail.Prices X Y Z G.vacuum)
    (h₁ : conjugate U X = X) (h₂ : conjugate U Y = Y) (h₃ : conjugate U Z = Z)
    (hK : Nest.Reduces u v K) :
    ∃ w W, Represents u v K (Window.form X Y Z P G.vacuum κ (step t) c b i o) w W := by
  have h₀ := f.seamless.planar.matrix ∅ isOpen_empty Bornology.isBounded_empty
  obtain ⟨D,hD,hd⟩ := Head.weighted (UniqueCFT.Entropy.PulseWord.Algebra.vacuum f.vacuum)
    l p hl hi he h₀ k u v f.fixed hb h₁ h₂ h₃ (f.motion _)
  obtain ⟨C,hC,hc⟩ := mass f a u v hb hK g m hx ho j ht h
  refine Estimate.represents (U := U) (C := D+C) ?_ (by positivity) f.vacuum
  intro β inst x z c hp hx hz
  simp only [Window.form,mul_add,Finset.sum_add_distrib,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hd c hp hx) (hc c hp hx hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
