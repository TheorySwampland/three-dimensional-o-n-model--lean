module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Alphabet
import Mathlib.Analysis.Complex.Circle

/-! The occurring characters, when closed under multiplication and inversion,
form a subgroup of the circle-valued functions on the stabilizer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Motion)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Alphabet

variable {G : Subgroup (Motion H)}

/-- A nonzero eigenvector of character χ occurs on the space. -/
@[expose] def occursOn (χ : Character G) : Prop := ∃ x, Has χ x ∧ x ≠ 0

@[expose] def neutral (G : Subgroup (Motion H)) : Character G := ⟨fun _ => 1,by simp⟩

theorem of_closed (h₀ : occursOn (neutral G))
    (h₁ : ∀ χ : Character G, occursOn χ → occursOn (inv χ))
    (h₂ : ∀ χ ψ : Character G, occursOn χ → occursOn ψ → occursOn (prod χ ψ)) :
    ∃ Γ : Type, ∃ _ : AddCommGroup Γ, Nonempty (Alphabet G Γ) := by
  let L : Subgroup (G → Circle) := {
    carrier := {f | ∃ χ : Character G, occursOn χ ∧ ∀ u, (f u : ℂ) = χ.val u}
    one_mem' := ⟨neutral G,h₀,fun _ => rfl⟩
    mul_mem' := by
      rintro f g ⟨χ,hχ,hf⟩ ⟨ψ,hψ,hg⟩
      refine ⟨prod χ ψ,h₂ χ ψ hχ hψ,fun u => ?_⟩
      change (f u : ℂ) * (g u : ℂ) = χ.val u * ψ.val u
      rw [hf,hg]
    inv_mem' := by
      rintro f ⟨χ,hχ,hf⟩
      refine ⟨inv χ,h₁ χ hχ,fun u => ?_⟩
      change (↑((f u)⁻¹) : ℂ) = conj (χ.val u)
      rw [Circle.coe_inv_eq_conj,hf]
  }
  let tag : Additive L → Character G := fun i => i.toMul.property.choose
  have he (i : Additive L) (u : G) : (tag i).val u = (i.toMul.val u : ℂ) :=
    (i.toMul.property.choose_spec.2 u).symm
  refine ⟨Additive L,inferInstance,⟨tag,?_,?_,?_,?_,?_⟩⟩
  · intro i j
    refine Subtype.ext (funext fun u => ?_)
    change (tag (i+j)).val u = (tag i).val u * (tag j).val u
    rw [he,he,he]
    rfl
  · intro u
    exact he 0 u
  · intro i j hij
    refine Additive.toMul.injective (Subtype.ext (funext fun u => Circle.ext ?_))
    rw [← he,← he,hij]
  · intro χ hχ
    let f : G → Circle := fun u => ⟨χ.val u,mem_sphere_zero_iff_norm.mpr (χ.property.1 u)⟩
    let v : L := ⟨f,χ,hχ,fun _ => rfl⟩
    exact ⟨Additive.ofMul v,Subtype.ext (funext fun u => he _ u)⟩
  · exact fun i => i.toMul.property.choose_spec.1

end Alphabet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
