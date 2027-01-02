module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Finite
import Mathlib.Tactic.Positivity

/-! One fixed refinement multiplier gives geometric convergence of every common finite survey on either side of the chosen circle, uniformly in the admissible cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {y Ω : H}
    {B : VonNeumannAlgebra H} {U : Motion H}
    {K : Submodule ℂ H} {s a b r u C q l A R t γ κ : ℝ}
    {N S T E : Set ℂ} {p : ℂ} {n j m : ℕ}
variable [TopologicalSpace.SeparableSpace H] {F : H → ℝ} {o : ℝ}
    {i : Cyclic B G.vacuum} {i' : Cyclic B.commutant G.vacuum}
local notation "P" => placed (planeNet G.net) s
local notation "T₀" => Window.ring p l o
local notation "E₀" => ball p b


variable [K.HasOrthogonalProjection]

theorem result (f : Charts P G.vacuum U K q)
    (g : Read.Dyadic.Detects P G.vacuum)
    (m : State G y s) (hy : ‖y‖ = 1) (ho : Reading.Ordinary P y G.vacuum κ)
    (ht : 0 < t) (hT : Target P κ p b) (ha : Select.Aligned κ t E₀) :
    ∃ j : ℕ, 8 ≤ j ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ l o,
      Pair P κ p b (step t N) l o →
      ∀ {B : VonNeumannAlgebra H}, P (Window.ring p l o) ≤ B →
      (∀ z ∈ closure (Window.ring p l o), P (ball z (step t N)) ≤ B) →
      ∀ (i : Cyclic B G.vacuum) (i' : Cyclic B.commutant G.vacuum),
      conjugate U B = B → Nest.Reduces i i' K →
      ∀ F, Survey.Face G y s κ p b (step t N) l o (step t (j*N)) B F →
      Signal.Estimate i i' U K
        (fun x => Window.mass P G.vacuum κ (step t) E₀ (Window.ring p l o) x - F x)
        (D*(1/2:ℝ)^N) := by
  obtain ⟨C,γ,hC,hγ,hf⟩ := schedule f g ht hT.ratio ha
  obtain ⟨A,hA,hL⟩ := Refinement.length_exists (Circles.ball p hT.positive)
  obtain ⟨j,hj,D,hD,hd⟩ := choice ht hγ hA.le hC.le q
  refine ⟨j,hj,D,hD,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with N hh hN l o hP B hi hw i i' hb hk F hF
  have hn : N+7 ≤ j*N := by
    have h := Nat.mul_le_mul_right N hj
    omega
  have h := hh _ hn hw (Gap.nonempty hP) i i' hb hk
  intro β inst x z c hp hx hz
  exact estimate h (summable ht hγ C q N) m f.vacuum hy ho g ht hL hi hP hn hF
    (by positivity) (hd N) c hp hx hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
