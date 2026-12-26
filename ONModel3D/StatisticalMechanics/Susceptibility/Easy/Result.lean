module

public import ONModel3D.StatisticalMechanics.Susceptibility.Easy.Ordered
public import ONModel3D.StatisticalMechanics.Susceptibility.Easy.Planar

/-! The planar and ordered cases of the axial product bound,
response/annulus.md (1). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Easy

open PhaseDiagram Filter

theorem bound {N : ℕ+} {β : ℝ} (hN : 2 ≤ N.val) (hβ : 0 < β) (hd : β ∈ divergenceSet N)
    (he : N.val = 2 ∨ spontaneousMagnetization N β ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ k : Fin 3,
      c * Real.log R ≤ (R : ℝ) * correlation (isotropicState N β) (Pi.single k (R : ℤ)) *
        boxSum (isotropicState N β) R := by
  rcases he with h | hm
  · have hn : N = 2 := PNat.eq h
    subst N
    obtain ⟨c, hc, hplanar⟩ := planar
    exact ⟨c, hc, (eventually_ge_atTop 16).mono (hplanar β hd)⟩
  exact ordered hN hβ hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Easy
