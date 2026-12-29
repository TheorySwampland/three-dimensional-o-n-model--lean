module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.Compact.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Global.Opening

/-! Verification on bounded open regions containing nonempty compact
supports suffices for the open-region multiplication property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Bornology Filter Loop.Time.Light Metric Set

variable {V : Ultrafilter Index} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S₀ : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {N : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ}

theorem Opens.of_bounded (h : ∀ ⦃E K R : Set ℂ⦄, IsOpen E → IsBounded E →
    IsCompact K → K.Nonempty → K ⊆ E → IsCompact R → Disjoint (closure E) R →
    ∀ ⦃M : VonNeumannAlgebra H⦄, Magnetic.Cover N E M →
    ∀ ⦃X Y⦄, Supported V t K X → Supported V t R Y → Grid.Method S₀ t R →
      Local S₀ M Y X) : Opens S₀ N t := by
  intro E K R ho hK hKE hR hER M hm X Y hx hy hmethod
  rcases K.eq_empty_or_nonempty with hnil|hne
  · subst K
    exact hx.local_of_empty
  obtain ⟨c,hc⟩ := hK.isBounded.exists_norm_le
  let E₀ := E ∩ ball 0 (c+1)
  have hE₀ : E₀ ⊆ E := inter_subset_left
  have hK₀ : K ⊆ E₀ := by
    intro x hx
    exact ⟨hKE hx,mem_ball.mpr (by rw [dist_zero_right]; exact (hc x hx).trans_lt (lt_add_one c))⟩
  exact h (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right) hK hne hK₀ hR
    (hER.mono_left (closure_mono hE₀)) (fun L hL hLE => hm L hL (hLE.trans hE₀)) hx hy hmethod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
