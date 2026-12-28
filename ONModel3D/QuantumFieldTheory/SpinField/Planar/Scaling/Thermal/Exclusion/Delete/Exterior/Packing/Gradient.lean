module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Step

/-! Integrate one vector-valued derivative over the admissible
positions of the next stress. Its support can be any measurable subset
of the allowed shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Finset E} {c B A : ℝ} {M : ℕ}

theorem Budget.integral (h : Budget ν S B) (hc : 0 < c) (hu : c ≤ 1) (hb : 0 < B)
    (hA : 0 ≤ A) (hm : ∀ y ∉ S, (shrinking S y).card ≤ M)
    {g : E → F} (hg : AEStronglyMeasurable g ν)
    (hh : ∀ᵐ y ∂ν, (Admits c S y → ‖g y‖ ≤ price (Insert.insert y S) * A) ∧
      (¬ Admits c S y → g y = 0)) :
    Integrable g ν ∧ ‖∫ y, g y ∂ν‖ ≤ price S * (rate c B M * (S.card+1) * A) := by
  have he : (∫⁻ y, ENNReal.ofReal ‖g y‖ ∂ν) ≤
      ENNReal.ofReal (price S * (rate c B M * (S.card+1) * A)) := by
    refine le_trans (lintegral_mono_ae ?_) (h.step hc hu hA hm)
    filter_upwards [hh] with y hy
    split
    · rename_i hp
      exact ENNReal.ofReal_le_ofReal (hy.1 hp)
    rename_i hp
    simp [hy.2 hp]
  refine ⟨⟨hg,(hasFiniteIntegral_iff_norm g).mpr
    (he.trans_lt ENNReal.ofReal_lt_top)⟩,(norm_integral_le_lintegral_norm g).trans ?_⟩
  have hp := price_pos S
  have hr := rate_pos hc hb M
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
