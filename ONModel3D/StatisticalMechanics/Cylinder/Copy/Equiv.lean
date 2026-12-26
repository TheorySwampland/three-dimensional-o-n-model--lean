module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Identification
import Mathlib.Tactic

/-! Copies as ordinary representation-theoretic multiplicity spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Representation
open Spectral (level)

variable {N d : ℕ+}

def copiesEquiv (R : Action N d) (L : ℕ+) (β b E : ℝ) (p : Option Momentum) :
    IntertwiningMap R (restricted N L β b E p) ≃ₗ[ℂ] copies β b L R p {E} :=
  identify (L := L) (β := β) (b := b) (E := E) (p := p) (V := block N L β b E p) R (restricted N L β b E p) ((level N L β b E).subtype.comp (block N L β b E p).subtype)
    (fun _ _ _ => rfl) (by
      intro f
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨Vacuum.mem_eigenspace.mp v.val.property,mem_block.mp v.property⟩
      rintro ⟨he,hp⟩
      exact ⟨⟨⟨f,Vacuum.mem_eigenspace.mpr he⟩,mem_block.mpr hp⟩,rfl⟩)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

def fullEquiv (R : Action N d) (L : ℕ+) (β b E : ℝ) :
    IntertwiningMap R (Character.action N L β b E) ≃ₗ[ℂ] copies β b L R none {E} :=
  identify (L := L) (β := β) (b := b) (E := E) (p := none) (V := level N L β b E) R (Character.action N L β b E) (level N L β b E).subtype (fun _ _ _ => rfl) (by
    intro f
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨Vacuum.mem_eigenspace.mp v.property,fun _ h => nomatch h⟩
    exact fun h => ⟨⟨f,Vacuum.mem_eigenspace.mpr h.1⟩,rfl⟩) Subtype.val_injective

variable {L : ℕ+} {β b E : ℝ} {p : Option Momentum} {R : Action N d}

theorem copiesEquiv_apply (F : IntertwiningMap R (restricted N L β b E p)) (x : Carrier d) :
    (copiesEquiv R L β b E p F).val x = (F x).val.val := rfl

theorem fullEquiv_apply (F : IntertwiningMap R (Character.action N L β b E)) (x : Carrier d) :
    (fullEquiv R L β b E F).val x = (F x).val := rfl

theorem fullEquiv_symm_apply (F : copies β b L R none {E}) (x : Carrier d) :
    ((fullEquiv R L β b E).symm F x).val = F.val x := by
  rw [← fullEquiv_apply,LinearEquiv.apply_symm_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
