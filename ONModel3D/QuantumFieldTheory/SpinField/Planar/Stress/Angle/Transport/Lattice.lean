module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Embedding
public import ONModel3D.StatisticalMechanics.Directional.Neighbor
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph

/-!
# Lattice bond transport

A nearest-neighbour embedding sends every internal bond to the unique
positive lattice bond with the prescribed unordered endpoints.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)
open Directional (adjacent mem_adjacent mem_adjacent_iff)

variable {D Ω : Finset Site}

namespace Transport

theorem bond_injective (D : Finset Site) :
    Function.Injective (fun d : ↥(internalBonds D) => s(start D d, stop D d)) := by
  intro d f h
  apply Subtype.ext
  apply Scalar.symEdge_injective
  exact congrArg (Sym2.map (Subtype.val : ↥D → Site)) h

theorem adjacent_bond (d : ↥(internalBonds D)) :
    (stop D d).val ∈ adjacent (start D d).val :=
  mem_adjacent.mpr ⟨d.val.2, Or.inl rfl⟩

theorem exists_bond {x y : ↥D} (h : y.val ∈ adjacent x.val) :
    ∃ d : ↥(internalBonds D), s(start D d, stop D d) = s(x,y) := by
  obtain ⟨d,hd⟩ := mem_adjacent_iff.mp h
  have hm : d ∈ internalBonds D := by
    apply mem_internal.mpr
    rcases hd with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · rw [hs,ht]
      exact ⟨x.property,y.property⟩
    · rw [hs,ht]
      exact ⟨y.property,x.property⟩
  refine ⟨⟨d,hm⟩, ?_⟩
  apply Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : ↥D → Site))
  exact Sym2.eq_iff.mpr hd

theorem bond_embedding (j : ↥D ↪ ↥Ω)
    (hedges : ∀ x y : ↥D, y.val ∈ adjacent x.val → (j y).val ∈ adjacent (j x).val) :
    ∃ k : ↥(internalBonds D) ↪ ↥(internalBonds Ω),
      ∀ d, s(start Ω (k d), stop Ω (k d)) = s(j (start D d), j (stop D d)) := by
  choose k hk using fun d : ↥(internalBonds D) => exists_bond (hedges _ _ (adjacent_bond d))
  have hi : Function.Injective k := by
    intro d f h
    apply bond_injective D
    apply Sym2.map.injective j.injective
    exact (hk d).symm.trans ((congrArg (fun e => s(start Ω e, stop Ω e)) h).trans (hk f))
  exact ⟨⟨k,hi⟩,hk⟩

theorem bond_equiv (e : ↥D ≃ ↥Ω)
    (hedges : ∀ x y : ↥D, y.val ∈ adjacent x.val ↔ (e y).val ∈ adjacent (e x).val) :
    ∃ k : ↥(internalBonds D) ≃ ↥(internalBonds Ω),
      ∀ d, s(start Ω (k d), stop Ω (k d)) = s(e (start D d), e (stop D d)) := by
  obtain ⟨k,hk⟩ := bond_embedding e.toEmbedding (fun x y => (hedges x y).mp)
  have hs : Function.Surjective k := by
    intro f
    have h : (e.symm (stop Ω f)).val ∈ adjacent (e.symm (start Ω f)).val := by
      rw [hedges,e.apply_symm_apply,e.apply_symm_apply]
      exact adjacent_bond f
    obtain ⟨d,hd⟩ := exists_bond h
    refine ⟨d,bond_injective Ω ?_⟩
    calc
      s(start Ω (k d), stop Ω (k d)) = Sym2.map e s(start D d, stop D d) := hk d
      _ = s(start Ω f, stop Ω f) := by rw [hd,Sym2.map_mk,e.apply_symm_apply,e.apply_symm_apply]
  exact ⟨Equiv.ofBijective k ⟨k.injective,hs⟩,hk⟩

end Transport

/-- The response is invariant under every lattice graph isomorphism,
including permutations and reversals of the coordinate axes. -/
theorem latticeCross_equiv (e : ↥D ≃ ↥Ω)
    (hedges : ∀ x y : ↥D, y.val ∈ adjacent x.val ↔ (e y).val ∈ adjacent (e x).val)
    (a b : ↥Ω → ℝ) : latticeCross D (a ∘ e) (b ∘ e) = latticeCross Ω a b := by
  obtain ⟨k,hk⟩ := Transport.bond_equiv e hedges
  exact Transport.cross_equiv e k hk (fun _ => betaChi) a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
