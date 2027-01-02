module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Sides
import Mathlib.Tactic.Positivity

/-! The original interior form has a bound on the centered magnetic readings of every enclosing disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Set Filter Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H}
    {Ω x z y : H} {F : H → ℝ} {C : ℝ}

structure Priced (B : VonNeumannAlgebra H) (Ω : H) (U : Motion H) (K : Submodule ℂ H)
    (F : H → ℝ) : Prop where
  same : conjugate U B = B
  cost : ∀ (u : Cyclic B Ω) (v : Cyclic B.commutant Ω),
    ∃ C : ℝ, 0 ≤ C ∧ Signal.Estimate u v U K F C

theorem Priced.present (h : Priced B Ω U K F) (hΩ : ‖Ω‖ = 1) : Signal.Present K B Ω F := by
  intro u v
  obtain ⟨C,hC,h⟩ := h.cost u v
  exact h.represents hC hΩ

open Refined.Surface (State)
variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]
    {q κ t s r b δ i o : ℝ} {c : ℂ}
local notation "M" => placed (planeNet G.net) s

theorem priced (f : Reservoir.Charts M G.vacuum U K q)
    (k : Rail.Rings M G.vacuum) (g : Read.Dyadic.Detects M G.vacuum) (m : State G x s)
    (hx : ‖x‖ = 1) (ho : Reading.Ordinary M x G.vacuum κ) (j : Pair M κ c b δ i o)
    (ht : 0 < t) (h : Select.Aligned κ t (ball c b)) (hr : o < r) :
    Priced (M (ball c r)) G.vacuum U K (Window.innerForm M G.vacuum κ (step t) c b i o) := by
  refine ⟨f.motion _,fun u v => ?_⟩
  obtain ⟨l,_⟩ := Local.ladder m j
  have p := Window.paid m f.vacuum hx ho j
  have w := UniqueCFT.Entropy.PulseWord.Algebra.vacuum f.vacuum
  have ht' := k c i b o j.cuts.pos j.cuts.lower j.cuts.upper
  have h₀ := f.seamless.planar.matrix ∅ isOpen_empty Bornology.isBounded_empty
  obtain ⟨D,hD,hd⟩ := Head.weighted w l p
    (f.seamless.planar.isotone (ball_subset_ball hr.le))
    (f.seamless.planar.isotone (empty_subset _)) (f.seamless.planar.locality (by simp)) h₀
    ht'.1 u v f.fixed (f.motion _) (f.motion _) (f.motion _) (f.motion _) (f.motion _)
  obtain ⟨C,hC,hc⟩ := Signal.mass f (Window.inner_room f.seamless i c hr) u v
    (f.motion _) (Nest.reduces f c ((j.target.positive.trans j.cuts.upper).trans hr) u v)
    g m hx ho j ht h
  refine ⟨D+C,add_nonneg hD hC,?_⟩
  intro β inst x z a hp hx hz
  simp only [Window.innerForm,Window.form,mul_add,Finset.sum_add_distrib,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hd a hp hx) (hc a hp hx hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
