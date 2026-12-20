module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ModeOrder
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Remove the transverse trigonometric tests from an integrated
positivity inequality, for an arbitrary finite transverse law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus

variable {d : Type} [Fintype d]

theorem modeSpan_expansion {P : C(UnitAddTorus d,ℂ)} (hp : P ∈ modeSpan d) :
    ∃ (I : Type) (_ : Fintype I) (z : I → d → ℤ) (c : I → ℂ),
      ∀ p, P p = ∑ i, c i * mFourier (z i) p := by
  unfold modeSpan at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z,rfl⟩ := h
    exact ⟨Unit,inferInstance,fun _ => z,fun _ => 1,by simp⟩
  | zero => exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨I,hI,z,c,hx⟩ := hx
    obtain ⟨J,hJ,u,b,hy⟩ := hy
    refine ⟨I ⊕ J,inferInstance,Sum.elim z u,Sum.elim c b,fun p => ?_⟩
    simp [Fintype.sum_sum_type,hx,hy]
  | smul a x _ hx =>
    obtain ⟨I,hI,z,c,hx⟩ := hx
    refine ⟨I,hI,z,fun i => a * c i,fun p => ?_⟩
    simp [hx,Finset.mul_sum,mul_assoc]

theorem ae_nonneg_of_mode_tests {μ : Measure (UnitAddTorus d)} [IsFiniteMeasure μ]
    {H : UnitAddTorus d → ℝ} (hi : Integrable H μ)
    (h : ∀ P ∈ modeSpan d, 0 ≤ ∫ p, ‖P p‖^2 * H p ∂μ) : 0 ≤ᵐ[μ] H := by
  let K (p) := |H p| + H p
  have hk (p) : 0 ≤ K p := neg_le_iff_add_nonneg.mp (neg_le_abs (H p))
  have hK : Integrable K μ := hi.abs.add hi
  let ν := μ.withDensity fun p => ENNReal.ofReal |H p|
  let ρ := μ.withDensity fun p => ENNReal.ofReal (K p)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hi.abs.hasFiniteIntegral
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hK.hasFiniteIntegral
  have hle : ν ≤ ρ := by
    apply measure_le_of_mode_squares
    intro P hP
    have hi' {F : UnitAddTorus d → ℝ} (hF : Integrable F μ) :
        Integrable (fun p => ‖P p‖^2 * F p) μ := by
      refine hF.bdd_mul (P.continuous.norm.pow 2).aestronglyMeasurable
        (c := ‖P‖^2) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm p) 2
    have hw {F : UnitAddTorus d → ℝ} (hF : Integrable F μ) (hpos : ∀ p, 0 ≤ F p) :
        (∫ p, ‖P p‖^2 ∂μ.withDensity (fun p => ENNReal.ofReal (F p))) =
          ∫ p, ‖P p‖^2 * F p ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hF.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun p => by
        dsimp only
        rw [ENNReal.toReal_ofReal (hpos p),smul_eq_mul,mul_comm])
    unfold ν ρ
    rw [hw hi.abs (fun _ => abs_nonneg _),hw hK hk]
    simp only [K,mul_add]
    rw [integral_add (hi' hi.abs) (hi' hi)]
    exact le_add_of_nonneg_right (h P hP)
  apply ae_nonneg_of_forall_setIntegral_nonneg hi
  intro s hs _
  have hb := hle s
  unfold ν ρ at hb
  rw [withDensity_apply _ hs,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.abs.integrableOn (Eventually.of_forall
      fun _ => abs_nonneg _),← ofReal_integral_eq_lintegral_ofReal hK.integrableOn
      (Eventually.of_forall hk),ENNReal.ofReal_le_ofReal_iff (integral_nonneg hk)] at hb
  unfold K at hb
  rw [integral_add hi.abs.integrableOn hi.integrableOn] at hb
  exact (le_add_iff_nonneg_right _).mp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
