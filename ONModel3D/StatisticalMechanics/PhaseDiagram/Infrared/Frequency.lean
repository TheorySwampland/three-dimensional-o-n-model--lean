module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Fourier

/-! The inverse Laplacian on nonzero torus modes, with the unnormalised
Fourier transform of a real source. The zero character contributes zero
when the sum is parametrised by lattice momenta. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open StatMech.FrontierA

variable {k : ℕ}

def frequencyCost (f : DyadicTorus k → ℝ) : ℝ :=
  (∑ χ ∈ (Finset.univ : Finset (Periodic.Frequency k)).erase 0,
    Complex.normSq (finiteTorusFourierCoeff f χ) / isingTorusCharacterDispersion χ) /
      (Fintype.card (DyadicTorus k) : ℝ)

theorem frequencyCost_nonneg (f : DyadicTorus k → ℝ) : 0 ≤ frequencyCost f := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun χ hχ => div_nonneg (Complex.normSq_nonneg _)
    (isingTorusCharacterDispersion_pos_of_ne_zero χ (Finset.mem_erase.mp hχ).1).le

theorem normSq_fourierCoeff_le {T : Type} [Fintype T] [AddCommGroup T]
    (f : T → ℝ) (χ : AddChar T ℂ) :
    Complex.normSq (finiteTorusFourierCoeff f χ) ≤ (∑ x, |f x|)^2 := by
  rw [Complex.normSq_eq_norm_sq,finiteTorusFourierCoeff]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem frequencyCost_eq_momentum (f : DyadicTorus k → ℝ) :
    frequencyCost f = 1 / (Fintype.card (DyadicTorus k) : ℝ) *
      ∑ p : DyadicTorus k, (isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹ *
        Complex.normSq (finiteTorusFourierCoeff f (isingTorusMomentumChar p)) := by
  let w (χ : Periodic.Frequency k) :=
    (isingTorusCharacterDispersion χ)⁻¹ * Complex.normSq (finiteTorusFourierCoeff f χ)
  have hz : w 0 = 0 := by simp [w,isingTorusCharacterDispersion]
  have he : (∑ χ ∈ Finset.univ.erase 0, w χ) = ∑ χ, w χ := by
    simpa only [hz,add_zero] using Finset.sum_erase_add Finset.univ w (Finset.mem_univ 0)
  rw [frequencyCost,div_eq_inv_mul,one_div]
  congr 1
  simp only [div_eq_inv_mul]
  exact he.trans (Equiv.sum_comp isingTorusMomentumEquiv w).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
