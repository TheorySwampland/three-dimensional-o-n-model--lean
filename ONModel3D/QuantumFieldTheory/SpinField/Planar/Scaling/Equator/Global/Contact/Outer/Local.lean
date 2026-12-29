module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.On

/-! The enlarged lattice regions are used only for the support of
bounded matrix families. They need not align with the digit partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra

variable {U : Ultrafilter Index} {D : Ultra.Flow Wave.Layer}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}

theorem Products.of_support (P Q : Patch)
    (h : ∀ᶠ p : Index in U, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1)
    (V : H →ₗᵢ[ℂ] D.regular U) (hv : Ultra.vector U Wave.state = (V Ω).val)
    (hA : ∀ X, Wave.On U P X → Recover.pullback V (D.compress U X) ∈ A)
    (hB : ∀ Y, Wave.On U Q Y → ∃ b ∈ B, ∀ x, D.compress U Y (V x) = V (b x))
    (hl : ∀ X Y, Wave.On U P X → Wave.On U Q Y → D.Local U X Y) :
    Products U (P.joint Q) (resolvent Ω A B) := by
  apply Products.patch P Q h V hv
  intro L _ X Y hx hy
  have hw := Wave.on_west P Q h X hx
  have he := (Wave.on_east P Q h Y hy).remove
    (h.mono fun _ hp => Plane.block_mono le_rfl (Finset.subset_union_right.trans hp))
  obtain ⟨b,hb,hb'⟩ := hB _ he
  exact ⟨hA _ hw, b, hb, hb', hl _ _ hw he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
