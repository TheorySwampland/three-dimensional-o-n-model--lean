module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Via
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Code

/-! Recover the smaller pair by decoding the finite records and
forgetting the measured rings. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Matrix Channel

variable {X Y I J U V Z : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [Fintype I] [Fintype J] [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    [Nonempty U] [Nonempty V]
    {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

theorem channel (a : X × U → I) (b : Y × V → J) {P : Matrix ((X × U) × (Y × V)) Z ℝ}
    {δ η : ℝ} (hp : ∀ x z, 0 ≤ P x z) (ht : ∑ z, ∑ x, P x z = 1)
    (he : leftError a P + rightError b P ≤ δ) (hη : 0 ≤ η)
    (h : let τ := Redraw.block (labelGram (labels a b P))
         Via K L η τ τ) :
    let ρ := P.map Real.sqrt * (P.map Real.sqrt)ᵀ
    Via K L (2 * Real.sqrt δ + (η + 2 * Real.sqrt δ))
      (((discardRecord X U).tensor (discardRecord Y V)).map ρ) ρ := by
  obtain ⟨ea,eb,da,db,h₁,h₂⟩ := code a b hp ht he
  have hd := mul_nonneg zero_le_two (Real.sqrt_nonneg δ)
  have h₃ := discard_decoder da db hd h₂
  apply Via.pre ea eb
  exact ((h.input hd h₁).post (add_nonneg hη hd) _ _).output h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
