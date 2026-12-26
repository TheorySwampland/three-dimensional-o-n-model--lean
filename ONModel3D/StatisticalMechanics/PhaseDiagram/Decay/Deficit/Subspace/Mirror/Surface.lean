module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Reading

/-! Centred coordinates on the plane do not contribute to the zero-field energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Table.Moment Finset

variable {N : ℕ+} {p : ℤ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b : ℝ} {R r k : ℕ} {M : Mesh A R r p ε} {i j : Fin N}

theorem signal_bound (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (x : Site) : Bounded (signalAt i j ν R x) :=
  continuous_bound (Mirror.signal_continuous i j ν R x)

/-- A reading already determined by the past has zero conditional deviation. -/
theorem zero_deviation {F : SpinConfiguration N → ℝ} (hF : Bounded F)
    (hm : Measurable[past N p] F) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ᵐ τ ∂draw ν p σ, F τ - (∫ τ, F τ ∂draw ν p σ) = 0 := by
  have h₁ := predict_draw ν p hF
  have h₂ := predict_draw ν p (hF.pow 2)
  rw [condExp_of_stronglyMeasurable (Screen.past_le p) hm.stronglyMeasurable
    (hF.integrable _)] at h₁
  rw [condExp_of_stronglyMeasurable (Screen.past_le p) (hm.pow_const 2).stronglyMeasurable
    ((hF.pow 2).integrable _)] at h₂
  filter_upwards [h₁, h₂] with σ hσ hσ'
  beta_reduce at hσ hσ'
  let ρ := draw ν p σ
  let m := ∫ τ, F τ ∂ρ
  have hsq : (∫ τ, (F τ - m)^2 ∂ρ) = 0 := by
    simp only [sub_sq]
    rw [integral_add (((hF.pow 2).sub ((hF.const_mul 2).mul_const m)).integrable ρ)
      (integrable_const _), integral_sub ((hF.pow 2).integrable ρ)
      (((hF.const_mul 2).mul_const m).integrable ρ), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change (∫ τ, F τ ^ 2 ∂draw ν p σ) - 2 * m * m + m ^ 2 = 0
    rw [← hσ', hσ]
    unfold m ρ
    ring
  have ha := (integral_eq_zero_iff_of_nonneg (fun τ => sq_nonneg (F τ - m))
    (((hF.sub (.const m)).pow 2).integrable ρ)).mp hsq
  filter_upwards [ha] with τ hτ
  exact sq_eq_zero_iff.mp hτ

namespace Basis

variable (P : Basis M k b)

theorem surface_measurable (a : P.Index) (ha : a.1 = none) :
    Measurable[past N p] (P.reading (signalAt i j ν R) a) := by
  rw [funext (P.reading_part _ a)]
  have hx (x : Site) (hx : x ∈ M.sites a.1) : Measurable[past N p] (signalAt i j ν R x) := by
    rw [ha] at hx
    have he : x 0 = p := (mem_filter.mp hx).2
    exact (Screen.signal_past (i := i) (j := j) (S := M.sites none) ⟨x, hx⟩ he.le).div_const _
  exact @Finset.measurable_fun_sum _ _ _ _ _ _ (past N p) _ _
    fun x h => (hx x h).const_mul _

theorem deviation (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a : P.Index) :
    let X := P.reading (signalAt i j ν R)
    let Y := P.forward (signalAt i j ν R)
    ∀ᵐ σ ∂ν.toMeasure, ∀ᵐ τ ∂draw ν p σ,
      X a τ - (∫ τ, X a τ ∂draw ν p σ) = Y a τ - (∫ τ, Y a τ ∂draw ν p σ) := by
  by_cases ha : a.1 = none
  · simpa only [forward, ite_eq_left ha, Pi.zero_apply, integral_zero, sub_zero] using
      zero_deviation (ν := ν) (P.reading_bounded (signal_bound i j ν R) a)
        (P.surface_measurable a ha)
  · simp [forward, ha]

/-- A term with at least one centred surface coordinate vanishes. Therefore the
same energy can be estimated using only the layers ahead of the mirror. -/
theorem energy_eq {J : Type} [Fintype J] (G : J → SpinConfiguration N → ℝ) (a : ℕ) :
    energy (draw ν p) (P.reading (signalAt i j ν R)) G a =ᵐ[ν.toMeasure]
      energy (draw ν p) (P.forward (signalAt i j ν R)) G a := by
  filter_upwards [ae_all_iff.mpr (P.deviation i j ν)] with σ hσ
  refine sum_congr rfl fun v _ => sum_congr rfl fun y _ =>
    congrArg (· ^ 2) (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr hσ] with τ hτ
  exact congrArg (· * G y τ) (prod_congr rfl fun a _ => hτ (v a))

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
