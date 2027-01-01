module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limiting belt term obeys the quarter bound on the entire
family of normalized preparations in the magnetic sector. -/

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
local notation "P" => placed (planeNet G.net) s
local notation "T₀" => ring c i o
local notation "E₀" => ball c b

variable [TopologicalSpace.SeparableSpace H]

theorem mass (f : Charts P G.vacuum U K q) (a : Window.Room P T₀ B)
    (u : Cyclic B G.vacuum) (v : Cyclic B.commutant G.vacuum)
    (hb : conjugate U B = B) (g : Read.Dyadic.Detects P G.vacuum)
    (m : State G x s) (hx : ‖x‖ = 1) (ho : Reading.Ordinary P x G.vacuum κ)
    (j : Pair P κ c b δ i o) (ht : 0 < t) (h : Select.Aligned κ t E₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y ∈ B.commutant, ‖Y G.vacuum‖ = 1 → star Y (Y G.vacuum) ∈ K →
      |Window.mass P G.vacuum κ (step t) E₀ T₀ (Y G.vacuum)| ≤ C * ‖Gap.average u v U Y‖ := by
  obtain ⟨n,⟨_,_,_,W,_,A,hA,k,hk⟩,hn⟩ :=
    ((f.scale a u v hb g m hx ho j ht h).and (Reservoir.room a ht)).exists
  obtain ⟨D,hD,hf⟩ := fixed u v f.fixed hb f.motion g a.inside hn k.trimmed
  refine ⟨D+A,by positivity,fun Y hy hz hK => ?_⟩
  obtain ⟨l,hl,h₁⟩ := hk Y hy hz hK
  rw [Window.mass_unit hz,add_mul,mul_comm A]
  have h₂ := hf Y hy hz l hl
  linarith only [abs_sub_abs_le_abs_sub
    (Window.edge P (Y G.vacuum) G.vacuum κ (step t) E₀ T₀) (Window.read κ (step t n) E₀ W l),
    h₂,show |Window.edge P (Y G.vacuum) G.vacuum κ (step t) E₀ T₀ - Window.read κ (step t n) E₀ W l| ≤
      ‖Gap.average u v U Y‖ * A by rw [abs_sub_comm]; exact h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
