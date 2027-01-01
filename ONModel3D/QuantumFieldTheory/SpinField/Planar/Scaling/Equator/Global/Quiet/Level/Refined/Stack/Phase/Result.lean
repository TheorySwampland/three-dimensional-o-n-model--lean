module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Length
import Mathlib.Tactic.Linarith

/-! Transfer radial band information from a nearby marker
to an angular interval on the same supporting circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase

open Set Metric Real
open Bow.Fan (Chart)
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Chart} {r a b j φ χ u : ℝ} {z : ℂ}

theorem phase (v : Sites g r) (ha : a ∈ Ioc (0:ℝ) (1/10^40))
    (hb : b ∈ Ioc (0:ℝ) (a/10^10)) (hj : |j| ≤ b) (hz : inBand g r b z)
    (he : dist z (P g r j φ) ≤ 100*a) :
    ∃ χ : ℝ, |χ| ≤ 10^6*a ∧ dist z (P g r j (φ+χ)) ≤ 10*b ∧
      |ordinate g r z| ≤ |sin (φ+χ)| ∧ (0 < ordinate g r z ↔ 0 < sin (φ+χ)) ∧
      ∀ s, z ∈ half g r s ↔ 0 < sin (s-(φ+χ)) := by
  have hb' : b ∈ Ioc (0:ℝ) (1/10^6) := ⟨hb.1,by linarith only [ha.2,hb.2]⟩
  obtain ⟨χ,hχ,hc,hs⟩ := principal φ (bearing g r z)
  have ht : P g r j (φ+χ) = P g r j (bearing g r z) := by
    rw [P,P,rotate,rotate,hc,hs]
  have hu : dist z (P g r j (φ+χ)) ≤ 10*b := ht.symm ▸ direct v hb' hj hz
  have hl := (length v j φ hχ).trans ((dist_triangle_left _ _ z).trans (add_le_add hu he))
  refine ⟨χ,by linarith only [hl,hb.2,ha.1],hu,?_⟩
  rw [hs]
  obtain ⟨h₀,h₁,h₂⟩ := direction v hb' hz
  refine ⟨h₀,h₁,fun s => ?_⟩
  rw [h₂,sin_sub,sin_sub,hc,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Phase
end
