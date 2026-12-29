module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Rank

/-! Pull the alternating cone back along the vacuum embedding.
A dual test in the compressed space reads any tensor whose vacuum
projection belongs to the original cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ProperCone ℝ (Space H)} {E : Submodule ℝ H} {Ω : H}

def compressed (C : ProperCone ℝ (Space H)) (E : Submodule ℝ H) (Ω : H) : ProperCone ℝ E :=
  C.comap ((bundle Ω).comp E.subtypeL)

theorem mem_compressed {x : E} : x ∈ compressed C E Ω ↔ wedge Ω x.val ∈ C :=
  Iff.rfl

theorem acute_compressed (hC : Thermal.Dose.Neutral.Acute C)
    (hΩ : ⟪Ω,Ω⟫_ℝ = 1) (hE : ∀ y ∈ E, ⟪y,Ω⟫_ℝ = 0) :
    Thermal.Dose.Neutral.Acute (compressed C E Ω) := by
  intro x hx y hy
  have h := hC _ (mem_compressed.mp hx) _ (mem_compressed.mp hy)
  rw [wedge_inner,hΩ,hE x.val x.property,mul_zero,sub_zero,one_mul] at h
  exact h

theorem dual_compressed {x : E} (hx : Thermal.Dose.Neutral.Dual (compressed C E Ω) x)
    {v : Space H} (hy : ∃ y ∈ E, wedge Ω y ∈ C ∧
      ∀ z ∈ E, ⟪wedge Ω z,v⟫_ℝ = ⟪z,y⟫_ℝ) :
    0 ≤ ⟪wedge Ω x.val,v⟫_ℝ := by
  obtain ⟨y,he,hc,h⟩ := hy
  rw [h x.val x.property]
  exact hx ⟨y,he⟩ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double
end
