module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Entry

/-! External tests for a fixed merging. Their truncation level may depend on the
layer, allowing the dual of a higher moment in the estimates of slow/fine.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset MeasureTheory

namespace Tower

variable {ι Ω : Type} [DecidableEq ι] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {S : Tower ι Ω μ}

/-- Replacing the fixed insertion leaves all the label invariants unchanged. -/
def attach (S : Tower ι Ω μ) (Z : Ω → ℝ) : Tower ι Ω μ := { S with extra := Z }

/-- Measurable space with the external factor observed on `E`. -/
@[instance_reducible] def observe (S : Tower ι Ω μ) (E : MeasurableSpace Ω)
    (j : ℕ) : Option ι → MeasurableSpace Ω
  | none => E
  | some i => @Tower.home ι Ω mΩ μ S j (some i)

/-- Pairing with products and separation after truncating the test at `T`.
The other observables keep exactly the same bounds as in `Good`. -/
structure Probe (S : Tower ι Ω μ) (Z : Ω → ℝ) : Prop where
  tame : Tame Z
  pairs : Pairs μ ι (2 * S.label) Z
  separate : ∃ E, Measurable[E] Z ∧
    ∀ j r, 1 ≤ r → r ≤ j → j ≤ S.last → ∃ T η : ℝ, 1 ≤ T ∧ 0 < η ∧ η * T = √(S.gain j) ∧
      (∫ ω, |Z ω - clip T Z ω| ∂μ ≤ √(S.gain j)) ∧
      ∀ C i, some i ∈ C → S.frame.free j C i → ∀ C' ⊆ C.erase (some i),
        ∀ (F : Ω → ℝ) (A : ℝ), Measurable[S.home j (some i)] F →
          (∀ ω, |F ω| ≤ A) → ∀ (G : Option ι → Ω → ℝ) (B : Option ι → ℝ),
          (∀ k ∈ C', Measurable[S.observe E j k] (G k) ∧ 0 ≤ B k ∧ ∀ ω, |G k ω| ≤ B k) →
            |∫ ω, (F ω - avg S.model.move (S.kernel r) F ω) * ∏ k ∈ C', G k ω ∂μ| ≤
              η * (A * ∏ k ∈ C', B k)

theorem Good.probe [IsProbabilityMeasure μ] (h : S.Good) : S.Probe S.extra := by
  refine ⟨h.extra_tame,pairs_of_square h.extra_tame h.extra_square,S.extraField,h.extra_field,
    fun j r hr hrj hj => ?_⟩
  have hp := h.gain_pos j
  have hs := Real.sqrt_pos.mpr hp
  have ht : 1 ≤ (√(S.gain j))⁻¹ := (one_le_inv₀ hs).mpr (Real.sqrt_le_one.mpr (h.gain_le j))
  refine ⟨_,_,ht,hp,?_,?_,?_⟩
  · rw [← div_eq_mul_inv,div_eq_iff hs.ne',Real.mul_self_sqrt hp.le]
  · simpa using mean_excess_le h.extra_tame h.extra_square (zero_lt_one.trans_le ht)
  intro C i hi hf C' hC F A hF ha G B hG
  exact h.separate j r hr hrj hj C i hi hf C' hC F A hF ha G B fun k hk => by
    cases k <;> exact hG _ hk

end Tower

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end
