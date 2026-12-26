module

public import ONModel3D.StatisticalMechanics.Cylinder.Assembly.Readings
public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Bulk.Result

/-! Assemble the spectrum with the bulk coefficient from ordinary finite-prism estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly

open Filter Stiffness

variable {N : ℕ+} {β ρ A : ℝ}

theorem periodic (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (h : ResponseLaw N β ρ A) (hp : Shape.Relative N β ρ)
    (ht : Shape.Typical N β (spontaneousMagnetization N β))
    (hj : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in Shape.widths,
      (L.val : ℝ)^2 / Angular.step L * Angular.gap N L β (Angular.step L) ≤
        ((N.val : ℝ)-1) * A + ε)
    (hc : ∀ r : ℕ, 0 < r → Concentration.Bulk N β r)
    (hw : Mixture.LowModes N β ρ A) :
    IsBulkStiffness N β ρ ∧ HasOscillatorSpectrum N β ρ (fun L => Vacuum.lead N L β) := by
  have hρ := h.onset.mpr hm
  have hA := hp.asymptotic hβ hρ hm ht
  refine ⟨Bulk.measured hN h hm, of_relative hN hβ hρ hm hp ht ?_ hc
    (hw.readings hβ.le hρ hA)⟩
  intro ε he
  have heq : ((N.val : ℝ)-1) * spontaneousMagnetization N β ^ 2 / ρ = (N.val - 1 : ℝ) * A := by
    rw [← (h.product hm).2]
    field_simp
  rw [heq]
  exact hj ε he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Assembly
end
