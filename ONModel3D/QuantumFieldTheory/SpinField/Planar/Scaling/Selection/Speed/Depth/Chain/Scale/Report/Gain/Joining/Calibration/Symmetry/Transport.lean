module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Collapse

/-! The source, the inserted word and the two tests transform
together. The exterior word may contribute a nonzero scalar,
including a minus sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Finset Gap
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} (β : Group3 →* Equiv.Perm A) (R : Group3 → E →L[ℝ] E)
    (P : Adjustment A E m r) (T : Children A E m → A → E)
    (K : Word A m → A → ℝ) {Ω : Type*} (D : Exterior Ω A E m)

def Closed : Prop :=
  ∀ (ω : Ω) (g : Group3), ∃ (τ : Ω) (c : ℝ), c ≠ 0 ∧
    D.source τ = move β R g (D.source ω) ∧
    (∀ w, D.base τ w = c * D.base ω ((pull β g m).symm w)) ∧
    (∀ i w, D.variation τ i w = c * D.variation ω (digit g.1 m i) ((pull β g m).symm w)) ∧
    (∀ x, D.test τ x = c * D.test ω (R g⁻¹ x))

theorem transport (hk : Equivariant β K) (hc : Closed β R D)
    (he : ∀ τ, Equation P T K (D.source τ) (D.base τ) (D.variation τ) (D.test τ))
    (ω : Ω) :
    Equation (average β R P) (output β R T) K (D.source ω) (D.base ω)
      (D.variation ω) (D.test ω) := by
  refine transfer β R P T K _ _ _ _ hk (fun g => ?_)
  obtain ⟨τ,c,hc',hs,hb,hv,ht⟩ := hc ω g
  intro a
  have h := he τ a
  simp only [hs,hb,hv,ht,mul_assoc,← mul_sum,← mul_add] at h
  exact mul_left_cancel₀ hc' h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
