module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Displacement
public import ONModel3D.StatisticalMechanics.Cylinder.High.Endpoint
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Result

/-! Displacement tails for the ordered ensemble. The upper cutoff can be
chosen independently of the field exponent and the requested polynomial order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

variable {N : ℕ+} {β ρ m δ : ℝ}

theorem ordered (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (B : ℕ+) : ∃ h₀ > (0:ℝ), h₀ ≤ 1 ∧ Mesoscopic N β B h₀ := by
  obtain ⟨h₀,hh,hh',hp⟩ := Cylinder.Tail.uniform hN hβ hm B
  exact ⟨h₀,hh,hh',mesoscopic hN hβ hh' hp⟩

theorem tail (hN : 2 ≤ N.val) (hβ : 0 < β) (hord : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/32) : Tail N β ρ m δ :=
  tail_of_posterior hN hβ hρ hm hδ hd (Cylinder.Tail.posterior hN hβ hord hρ hm hδ hd)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
