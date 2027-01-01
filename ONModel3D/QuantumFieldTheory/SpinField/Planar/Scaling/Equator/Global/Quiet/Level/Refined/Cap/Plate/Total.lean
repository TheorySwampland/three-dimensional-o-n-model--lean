module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Image.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Restriction
import Mathlib.Tactic.Positivity

/-! Add the fixed and limiting terms on the same physical
quarter strip. Only the preparation is restricted to the sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate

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

theorem total (f : Charts P G.vacuum U K q) (a : Window.Room P T₀ B)
    (u : Cyclic B G.vacuum) (v : Cyclic B.commutant G.vacuum)
    (hb : conjugate U B = B) (g : Read.Dyadic.Detects P G.vacuum)
    (m : State G x s) (hx : ‖x‖ = 1) (ho : Reading.Ordinary P x G.vacuum κ)
    (j : Pair P κ c b δ i o) (ht : 0 < t) (h : Select.Aligned κ t E₀)
    (l : Ladder X Y Z G.vacuum) (p : Belt.Paid G.vacuum X Y Z) (hl : Z ≤ B)
    (hi : P ∅ ≤ X) (he : Apart (P ∅) Y) (k : Rail.Prices X Y Z G.vacuum)
    (h₁ : conjugate U X = X) (h₂ : conjugate U Y = Y) (h₃ : conjugate U Z = Z)
    (hK : G.vacuum ∈ K) (ha : B ≤ A) (hp : Gap.Preserves A K)
    (hf : Blend.Affine A G.vacuum (Window.form X Y Z P G.vacuum κ (step t) c b i o)) :
    ∃ C, Image.Estimate A u v U (Window.form X Y Z P G.vacuum κ (step t) c b i o) C := by
  have h₀ := f.seamless.planar.matrix ∅ isOpen_empty Bornology.isBounded_empty
  obtain ⟨D,hD,hd⟩ := Head.bound (UniqueCFT.Entropy.PulseWord.Algebra.vacuum f.vacuum) l p hl hi he h₀ k u v f.fixed hb h₁ h₂ h₃ (f.motion _)
  obtain ⟨C,hC,hc⟩ := mass f a u v hb g m hx ho j ht h
  refine ⟨D+C,ha,f.vacuum,f.fixed,hb,hf,by positivity,fun W hw hn => ?_⟩
  rw [Window.form,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hd _ (anti ha hw) hn)
    (hc _ (anti ha hw) hn (hp _ (star_mem hw) _ (hp _ hw _ hK))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
