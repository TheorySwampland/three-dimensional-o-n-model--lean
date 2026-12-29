module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Definition
import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! An injective vertex map determines distinct host edge labels whenever the
lattice edges are mapped with their unordered endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network

open StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

variable {V E : Type} {n : ℕ} (G : Network V E) (point : Site → V) (index : LatticeBond → E)
    (hp : Set.InjOn point (box n : Set Site))
    (hj : ∀ b ∈ internalBonds (box n), G.Joins (index b) (point b.1) (point (target b)))

include hp hj in
theorem index_inj_of_join : Set.InjOn index (internalBonds (box n) : Set LatticeBond) := by
  intro e he f hf hh
  obtain ⟨he₁,he₂⟩ := mem_internal.mp he
  obtain ⟨hf₁,hf₂⟩ := mem_internal.mp hf
  have hE := hj e he
  have hF := hj f hf
  rw [← hh] at hF
  have hend : (point f.1 = point e.1 ∧ point (target f) = point (target e)) ∨
      (point f.1 = point (target e) ∧ point (target f) = point e.1) := by
    rcases hE with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rcases hF with ⟨hs',ht'⟩ | ⟨hs',ht'⟩
    · exact .inl ⟨hs'.symm.trans hs,ht'.symm.trans ht⟩
    · exact .inr ⟨ht'.symm.trans ht,hs'.symm.trans hs⟩
    · exact .inr ⟨hs'.symm.trans hs,ht'.symm.trans ht⟩
    · exact .inl ⟨ht'.symm.trans ht,hs'.symm.trans hs⟩
  exact Directional.bond_unique (.inl ⟨rfl,rfl⟩) (hend.imp
    (fun ⟨h₁,h₂⟩ => ⟨hp hf₁ he₁ h₁,hp hf₂ he₂ h₂⟩)
    (fun ⟨h₁,h₂⟩ => ⟨hp hf₁ he₂ h₁,hp hf₂ he₁ h₂⟩))

def chartOfJoin : Chart G n where
  vertex := ⟨fun x => point x.val,fun a b h => Subtype.ext (hp a.property b.property h)⟩
  edge := ⟨fun b => index b.val,fun a b h =>
    Subtype.ext (G.index_inj_of_join point index hp hj a.property b.property h)⟩
  ends b := hj b.val b.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network
end
