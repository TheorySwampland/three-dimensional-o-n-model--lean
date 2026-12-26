module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Definition

/-! Sample the mark only after the short radius and the stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Collision.Lower (zone)
open Collision.Vertical (Pick)

def sample (q : Cycle) (Δ : ℝ) : Filter Pick :=
  q.phase.bind fun p => Filter.map (Prod.mk p) (Filter.principal ↑((zone Δ p.1).sites p.2.2))

theorem sample_iff {q : Cycle} {Δ : ℝ} {P : Pick → Prop} :
    (∀ᶠ t in sample q Δ, P t) ↔ ∀ᶠ p in q.phase, ∀ l ∈ (zone Δ p.1).sites p.2.2, P (p,l) := by
  simp only [sample, eventually_bind, eventually_map, eventually_principal, Finset.mem_coe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
end
