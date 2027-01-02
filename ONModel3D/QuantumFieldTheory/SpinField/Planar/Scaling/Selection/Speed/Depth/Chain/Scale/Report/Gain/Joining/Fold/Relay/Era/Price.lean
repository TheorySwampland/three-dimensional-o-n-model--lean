module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Invoice

/-! Spend the common terminal allowance on the measured row itself at any requested lower order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Finset WordJet TreeJet
open scoped Classical

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {S : System (↥V → A) κ} {d : Fee κ} {P : Panel (↥V → A)}
    {O : (↥V → A) → Direction} {k : ℕ}

theorem priced
    (h : Rated S d P O d.k (Compare.signed d (6*d.D)) (Compare.expense d (6*d.D)))
    (hk : k ≤ d.k) :
    Rated S d P O k (Compare.charge d) (Compare.cap d) := by
  have hD := zero_le_one.trans d.u.height
  have hH := zero_le_one.trans d.u.tuning.weight
  have hM := zero_le_one.trans d.u.forward.1
  have hδ := (Layout.precision_pos d.u).le
  have hu : 0 ≤ Compare.expense d d.D := mul_nonneg hH (pow_nonneg hD _)
  have hv : 0 ≤ Compare.signed d d.D := mul_nonneg hH
    (mul_nonneg (add_nonneg zero_le_one hδ) (mul_nonneg (pow_nonneg hD _) hM))
  have h₁ : Compare.signed d (6*d.D) ≤ Compare.charge d := le_add_of_nonneg_left hv
  have h₂ : Compare.expense d (6*d.D) ≤ Compare.cap d := le_add_of_nonneg_left hu
  refine ⟨hk,h.local_nonneg.trans h₁,h.guard.mono (Set.Subset.rfl) h₂,?_⟩
  intro f m hm hf
  refine (test_le hk _ _).trans ((h.report_bound f m hm hf).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (P.charge.mass_pos ..))
    (mul_le_mul_of_nonneg_right h₂ d.positive)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
