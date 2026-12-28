module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber

/-! Below every nonmagnetic bottom the entire physical band is
magnetic. A rank estimate in the magnetic sector therefore suffices
for arbitrary internally invariant centered physical insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Selection.Threshold
open scoped InnerProductSpace

variable {P : Fiber} {d : ℝ} {Ω x y : P.E}

theorem band_le_magnetic (h : ∀ χ, d < P.bottom χ) :
    band P.heat d ≤ P.magnetic := by
  refine iSup_le fun e z hz => P.mem_magnetic.mpr fun χ => ?_
  by_contra hn
  exact (h χ).not_ge ((P.bottom_le hz hn).trans e.property)

def singlet (P : Fiber) (Ω : P.E) (d : ℝ) : Submodule ℝ P.E :=
  ((P.magnetic ⊓ P.invariant) ⊓ (ℝ ∙ Ω)ᗮ) ⊓ band P.heat d

instance singlet_finite : FiniteDimensional ℝ (singlet P Ω d) :=
  Submodule.finiteDimensional_of_le (show singlet P Ω d ≤ band P.heat d from inf_le_right)

/-- The gap for the charged sector and a multiplicity bound in
the magnetic sector are independent inputs. -/
structure Gap (P : Fiber) (Ω : P.E) (d : ℝ) : Prop where
  charge : ∀ χ, d < P.bottom χ
  simple : Module.finrank ℝ (singlet P Ω d) ≤ 1

theorem Gap.collinear (h : Gap P Ω d)
    (hx : x ∈ singlet P Ω d) (hy : y ∈ singlet P Ω d) (h0 : y ≠ 0) :
    ∃ c : ℝ, x = c • y := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h.simple
  obtain ⟨a,ha⟩ := hv ⟨x,hx⟩
  obtain ⟨b,hb⟩ := hv ⟨y,hy⟩
  have h₁ : a • (v : P.E) = x := congrArg Subtype.val ha
  have h₂ : b • (v : P.E) = y := congrArg Subtype.val hb
  have hb' : b ≠ 0 := by
    intro he
    exact h0 (h₂.symm.trans (by rw [he,zero_smul]))
  exact ⟨a/b,by rw [← h₁,← h₂,smul_smul,div_mul_cancel₀ _ hb']⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
