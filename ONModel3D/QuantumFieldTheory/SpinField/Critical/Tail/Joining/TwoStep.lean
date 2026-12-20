module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal.Reflection

/-! The zero and one-step tail pairings give the same mixed value.
After the common reflection the second test translates in the
opposite direction, canceling the displacement of the second draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open Layer Removal

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem reflect_step (x : Site) : reflectSite (step + x) = -step + reflectSite x := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [step]
    ring
  · simp [reflectSite_of_ne _ hi,step,hi]

theorem mirror_translate (F : Test N) :
    (translate step F).comp (mirror N) = translate (-step) (F.comp (mirror N)) := by
  apply ContinuousMap.ext
  intro σ
  apply congrArg F
  funext x
  change σ (reflectSite (step+x)) = σ (-step+reflectSite x)
  rw [reflect_step]

theorem translated_product (ht : IsTranslationInvariant μ) (u v : Site) (F G : Test N) :
    (∫ p, F p.1 * translate u G p.2 ∂(law μ v).toMeasure) =
      ∫ σ, P μ F σ * P μ G (shift (v+u) σ) ∂μ.toMeasure := by
  rw [law_product ht]
  have hv : MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := ht v
  apply integral_congr_ae
  filter_upwards [hv.quasiMeasurePreserving.tendsto_ae.eventually (P_shift ht u G)] with σ hσ
  rw [hσ,Function.comp_apply]
  have he : shift u (shift v σ) = shift (v+u) σ := by funext x; simp [shift,add_assoc]
  rw [he]

theorem reflected_product (ρ : ProbabilityMeasure (Pair N))
    (hρ : ρ.map reflectPair = ρ) (F G : Test N) :
    (∫ p, F p.1 * G p.2 ∂ρ.toMeasure) =
      ∫ p, (F.comp (mirror N)) p.1 * (G.comp (mirror N)) p.2 ∂ρ.toMeasure := by
  simpa only [hρ] using integral_reflected ρ F G

theorem reflected_square (ht : IsTranslationInvariant μ)
    (h₀ : (law μ 0).map reflectPair = law μ 0) (F : Test N) :
    (∫ σ, (P μ F σ)^2 ∂μ.toMeasure) =
      ∫ σ, (P μ (F.comp (mirror N)) σ)^2 ∂μ.toMeasure := by
  have he := reflected_product _ h₀ F F
  rw [law_product ht,law_product ht] at he
  simpa only [sq,show shift (N := N) 0 = id by funext σ x; simp [shift],id_eq] using he

theorem two_step_integral (ht : IsTranslationInvariant μ)
    (h₀ : (law μ 0).map reflectPair = law μ 0)
    (h₁ : (law μ step).map reflectPair = law μ step) (F : Test N) :
    (∫ σ, P μ F σ * P μ F (shift (step+step) σ) ∂μ.toMeasure) =
      ∫ σ, (P μ F σ)^2 ∂μ.toMeasure := by
  have he := reflected_product _ h₁ F (translate step F)
  rw [mirror_translate,translated_product ht,translated_product ht,add_neg_cancel] at he
  rw [reflected_square ht h₀]
  simpa only [sq,show shift (N := N) 0 = id by funext σ x; simp [shift],id_eq] using he

theorem step_add_ne : step + step ≠ 0 := by
  intro he
  have hh := congrFun he 0
  norm_num [step] at hh

theorem ae_fixed_of_pair (ht : IsTranslationInvariant μ) {v : Site}
    {X : SpinConfiguration N → ℝ} (hX : MemLp X 2 μ.toMeasure)
    (he : (∫ σ, X σ * X (shift v σ) ∂μ.toMeasure) = ∫ σ, (X σ)^2 ∂μ.toMeasure) :
    X ∘ shift v =ᵐ[μ.toMeasure] X := by
  have hv : MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := ht v
  let Y := X ∘ shift v
  have hY : MemLp Y 2 μ.toMeasure := hX.comp_measurePreserving hv
  have hprod : Integrable (fun σ => X σ * Y σ) μ.toMeasure := hX.integrable_mul hY
  have hy : (∫ σ, (Y σ)^2 ∂μ.toMeasure) = ∫ σ, (X σ)^2 ∂μ.toMeasure :=
    hv.integral_comp (shift_embedding N v) (fun σ => (X σ)^2)
  have hz : (∫ σ, (Y σ - X σ)^2 ∂μ.toMeasure) = 0 := by
    have hid (σ) : (Y σ - X σ)^2 = (Y σ)^2 + (X σ)^2 - 2 * (X σ * Y σ) := by ring
    simp only [hid]
    have hplus : Integrable (fun σ => (Y σ)^2 + (X σ)^2) μ.toMeasure :=
      hY.integrable_sq.add hX.integrable_sq
    rw [integral_sub hplus (hprod.const_mul _),
      integral_add hY.integrable_sq hX.integrable_sq,integral_const_mul,hy]
    change (∫ σ, X σ * Y σ ∂μ.toMeasure) = _ at he
    rw [he]
    ring
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun σ => sq_nonneg (Y σ - X σ)) (hY.sub hX).integrable_sq).mp hz
  exact hzero.mono fun σ hσ => sub_eq_zero.mp (sq_eq_zero_iff.mp hσ)

theorem two_step (ht : IsTranslationInvariant μ)
    (h₀ : (law μ 0).map reflectPair = law μ 0)
    (h₁ : (law μ step).map reflectPair = law μ step) (F : Test N) :
    P μ F ∘ shift (step+step) =ᵐ[μ.toMeasure] P μ F :=
  ae_fixed_of_pair ht (P_memLp μ F) (two_step_integral ht h₀ h₁ F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
