module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Gibbs state of a homogeneous field costs at most a surface factor on a
cube against the periodic law in the same field, whenever the cube embeds into
the torus, continuity/resample.md and continuity/scalar-variance/field.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

open FixedCenter.Large.Response (siteWeight continuous_siteWeight)

/-- The periodic law in the field. -/
def fieldTorus (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ) :
    ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β p).toMeasure.tilted fun η => ∑ t, H * ⟪e.val, (η t).val⟫_ℝ,
    isProbabilityMeasure_tilted ((continuous_finsetSum _ fun t _ => continuous_const.mul
      (continuous_const.inner (continuous_subtypeVal.comp
        (continuous_apply t)))).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

theorem integral_fieldTorus (β : ℝ) (p : Site →+ T) (e : Spin N) (H : ℝ)
    (F : PeriodicConfig N T → ℝ) :
    (∫ η, F η ∂(fieldTorus β p e H).toMeasure) = periodMean β p e H F := by
  have hs (η : PeriodicConfig N T) : Real.exp (∑ t, H * ⟪e.val, (η t).val⟫_ℝ) =
      siteWeight (spinWeight e H) η := Real.exp_sum _ _
  have h1 : (∫ η, F η ∂(fieldTorus β p e H).toMeasure) =
      (∫ η, F η * siteWeight (spinWeight e H) η ∂(torusLaw N β p).toMeasure) /
        ∫ η, siteWeight (spinWeight e H) η ∂(torusLaw N β p).toMeasure := by
    rw [fieldTorus, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [hs, smul_eq_mul]
    ring
  rw [h1, integral_torusLaw, integral_torusLaw,
    div_div_div_cancel_right₀ (torusPartition_pos N β p).ne', periodMean]
  refine congrArg₂ (· / ·) (integral_congr_ae (ae_of_all _ fun η => ?_))
    (integral_congr_ae (ae_of_all _ fun η => ?_))
  · simp only [periodWeight]
    ring
  · simp only [periodWeight]
    ring

omit [AddCommGroup T] in
theorem siteWeight_overwrite (e : Spin N) (H : ℝ) {Λ : Finset Site} (j : ↥Λ ↪ T)
    (ζ : PeriodicConfig N T) : ∃ c : ℝ, 0 < c ∧ ∀ η : Pattern N Λ,
      siteWeight (spinWeight e H) (overwrite j ζ η) =
        Real.exp (Upper.fieldEnergy e H Λ η) * c := by
  let J := {t : T // t ∉ Set.range j}
  let d : ↥Λ ⊕ J ≃ T :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  refine ⟨∏ t : J, spinWeight e H (ζ t.val), Finset.prod_pos fun _ _ => Real.exp_pos _,
    fun η => ?_⟩
  rw [siteWeight, ← d.prod_comp, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun t _ => ?_)
  · rw [Upper.fieldEnergy, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show d (.inl i) = j i from rfl, overwrite_at]
    rfl
  · exact congrArg _ (overwrite_outside j ζ η t.property)

/-- The comparison of a field state with the periodic law on a cube. -/
theorem integral_le_period (hν : IsFieldGibbs β e H ν) (r : ℕ)
    (hp : Set.InjOn p (neighborhood (box (r+1)) : Set Site)) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) (h0 : ∀ σ, 0 ≤ F σ) (hd : DependsOn F (box (r+1) : Set Site)) :
    (∫ σ, F σ ∂ν.toMeasure) ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
      ∫ σ, F σ ∂(periodLaw p (fieldTorus β p e H)).toMeasure := by
  let Λ := box (r+1)
  let K := Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ))
  let m := ∫ σ, F σ ∂ν.toMeasure
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let G (η : Pattern N Λ) : ℝ := F (fillRegion Λ σ₀ η)
  have hG : Continuous G := hF.comp (continuous_fill Λ σ₀)
  have hfill (σ : SpinConfiguration N) (η : Pattern N Λ) : F (fillRegion Λ σ η) = G η :=
    hd fun x hx => by
      rw [fillRegion, fillRegion, dite_eq_left (show x ∈ Λ from hx),
        dite_eq_left (show x ∈ Λ from hx)]
  have hm (σ : SpinConfiguration N) :
      m ≤ K * fieldExpectation β e H Λ (fun x => (σ x).val) G := by
    have h1 := integral_fieldResample hν Λ ⟨F, hF⟩
    have h2 (τ : SpinConfiguration N) : fieldResample β e H Λ ⟨F, hF⟩ τ ≤
        K * fieldExpectation β e H Λ (fun x => (σ x).val) G := by
      have he : fieldResample β e H Λ ⟨F, hF⟩ τ =
          fieldExpectation β e H Λ (fun x => (τ x).val) G :=
        congrArg (fieldExpectation β e H Λ fun x => (τ x).val) (funext (hfill τ))
      rw [he]
      exact expectation_le_exterior β e H r τ σ hG fun η => h0 _
    refine h1.symm.trans_le ((integral_mono ((continuous_fieldResample β e H Λ
      ⟨F, hF⟩).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)
      h2).trans_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  let j := patchEmbedding p Λ (hp.mono (subset_neighborhood Λ))
  let P (ζ : PeriodicConfig N T) : ℝ := (K * F (extendPeriod p ζ) - m) * periodWeight β p e H ζ
  have hFe : Continuous fun ζ : PeriodicConfig N T => F (extendPeriod p ζ) :=
    hF.comp (continuous_extendPeriod N p)
  have hP : Continuous P :=
    ((continuous_const.mul hFe).sub continuous_const).mul (continuous_periodWeight β p e H)
  have hpos : 0 ≤ ∫ ζ, P ζ ∂spinProduct N T := by
    refine integral_nonneg_of_overwrite j (integrable_period hP) fun ζ => ?_
    obtain ⟨c, hc⟩ := factor_torusWeight β hp ζ
    obtain ⟨c', hc0', hc'⟩ := siteWeight_overwrite e H j ζ
    let q (η : Pattern N Λ) := Real.exp (Upper.fieldEnergy e H Λ η) *
      weight β Λ (fun x => (extendPeriod p ζ x).val) η
    have hc0 : 0 < c := by
      have h1 := hc fun i => σ₀ i.val
      have h2 : 0 < torusWeight β p (overwrite j ζ fun i => σ₀ i.val) := Real.exp_pos _
      rw [h1] at h2
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h2
    have hq : Continuous q := (Upper.continuous_fieldEnergy e H Λ).rexp.mul (continuous_weight β Λ _)
    have hi {G : Pattern N Λ → ℝ} (hG : Continuous G) : Integrable G (reference N Λ) :=
      hG.integrable_of_hasCompactSupport (.of_compactSpace _)
    have he (η : Pattern N Λ) : P (overwrite j ζ η) =
        c * c' * (K * (G η * q η) - m * q η) := by
      have h1 : F (extendPeriod p (overwrite j ζ η)) = G η := by
        rw [← hfill (extendPeriod p ζ) η]
        refine hd fun x hx => ?_
        exact extend_overwrite (subset_neighborhood Λ) hp ζ η x (subset_neighborhood Λ hx)
      simp only [P, periodWeight, h1]
      rw [hc' η]
      have h2 : torusWeight β p (overwrite j ζ η) =
        weight β Λ (fun x => (extendPeriod p ζ x).val) η * c := hc η
      rw [h2]
      unfold q
      ring
    have hqp (η : Pattern N Λ) : 0 < q η := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hq0 : 0 < ∫ η, q η ∂reference N Λ := by
      have hh := integral_exp_pos (μ := reference N Λ) (f := fun η => Real.log (q η))
        (by simpa only [Real.exp_log (hqp _)] using hi hq)
      simpa only [Real.exp_log (hqp _)] using hh
    have hb := hm (extendPeriod p ζ)
    rw [Upper.fieldExpectation_quotient, ← mul_div_assoc, le_div_iff₀ hq0] at hb
    change 0 ≤ ∫ η, P (overwrite j ζ η) ∂reference N Λ
    simp only [he]
    have i1 : Integrable (fun η => K * (G η * q η)) (reference N Λ) := (hi (hG.mul hq)).const_mul K
    have i2 : Integrable (fun η => m * q η) (reference N Λ) := (hi hq).const_mul m
    rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, integral_const_mul]
    exact mul_nonneg (mul_pos hc0 hc0').le (sub_nonneg.mpr hb)
  rw [integral_periodLaw p _ hF, integral_fieldTorus, periodMean, ← mul_div_assoc,
    le_div_iff₀ (integral_periodWeight_pos β p e H)]
  have hs : (∫ ζ, P ζ ∂spinProduct N T) =
      K * (∫ ζ, F (extendPeriod p ζ) * periodWeight β p e H ζ ∂spinProduct N T) -
        m * ∫ ζ, periodWeight β p e H ζ ∂spinProduct N T := by
    have h1 : Integrable (fun ζ : PeriodicConfig N T => K * (F (extendPeriod p ζ) *
        periodWeight β p e H ζ)) (spinProduct N T) :=
      (integrable_period (hFe.mul (continuous_periodWeight β p e H))).const_mul K
    have h2 : Integrable (fun ζ : PeriodicConfig N T => m * periodWeight β p e H ζ)
        (spinProduct N T) := (integrable_period (continuous_periodWeight β p e H)).const_mul m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun ζ => by simp only [P]; ring)
  rw [hs] at hpos
  exact sub_nonneg.mp hpos

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
