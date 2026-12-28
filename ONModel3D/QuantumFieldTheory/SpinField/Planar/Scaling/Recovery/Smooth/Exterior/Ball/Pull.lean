module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Transformation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Transport

/-!
# Pulling a separation bound back through a shifted inversion

The pole lies outside both closed regions. Compactness is needed
only before the last inversion, even if the image touches the pole.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical Stress MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (inv)

variable {μ : FieldLaw 2} {U V A B : Set (Point 2)} {C k Δ : ℝ} {b : Point 2}

private theorem support (hU : IsClosed U) (f : Compact U) :
    tsupport ⇑f.val ⊆ U :=
  closure_minimal (fun x hx => Classical.byContradiction fun he => hx (f.property.2 x he)) hU

theorem Separated.pull (h : Separated μ A B C) (hc : ConformalLaw μ Δ)
    (hU : IsClosed U) (hV : IsClosed V) (hk : 0 < k)
    (hu : ∀ x ∈ U, shift k b x ≠ 0 ∧ inv (shift k b x) ∈ A)
    (hv : ∀ x ∈ V, shift k b x ≠ 0 ∧ inv (shift k b x) ∈ B) :
    Separated μ U V C := by
  have hf (i) : HasCompactSupport ⇑(source U V i) := by
    cases i with
    | inl f => exact f.property.1
    | inr f => exact f.property.1
  obtain ⟨g,hg,hs⟩ := similarity hc hf hk b
  have ht : Continuous (shift k b) := by unfold shift; fun_prop
  have hm (i) : HasCompactSupport ⇑(g i) :=
    ((hf i).isCompact.image ht).of_isClosed_subset (isClosed_tsupport _) (hs i)
  have h₀ (i) : 0 ∉ tsupport ⇑(g i) := by
    intro he
    obtain ⟨x,hx,eq⟩ := hs i he
    cases i with
    | inl f => exact (hu x (support hU f hx)).1 eq
    | inr f => exact (hv x (support hV f hx)).1 eq
  obtain ⟨u,hq,hw⟩ := inversion hc hm h₀
  refine h.transport u ?_ ?_ (hg.trans hq)
  · intro i x hx
    by_contra he
    obtain ⟨y,hy,rfl⟩ := hw (.inl i) he
    obtain ⟨z,hz,rfl⟩ := hs (.inl i) hy
    exact hx (hu z (support hU i hz)).2
  intro i x hx
  by_contra he
  obtain ⟨y,hy,rfl⟩ := hw (.inr i) he
  obtain ⟨z,hz,rfl⟩ := hs (.inr i) hy
  exact hx (hv z (support hV i hz)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
