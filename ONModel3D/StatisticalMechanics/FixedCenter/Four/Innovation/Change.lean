module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Translation
import Mathlib.Tactic

/-! Small shifts have integrable likelihoods against the weight. Only the
upper estimate on the translated weight is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

variable {ι : Type} [Fintype ι] {m : ℕ} {Δ r L : ℝ}
  {v : Sample m ι} {D F : Sample m ι → ℝ}

theorem continuous_pairing (v : Sample m ι) :
    Continuous (pairing v) := by
  unfold pairing
  fun_prop

theorem change (hΔ : 0 < Δ) (v : Sample m ι) (r : ℝ)
    (hd : Measurable D) (hi : Integrable (fun W => D (W + r • v)) (law m ι Δ)) :
    Integrable (fun W => Real.exp (exponent Δ v r W) * D W) (law m ι Δ) ∧
    (∫ W, Real.exp (exponent Δ v r W) * D W ∂law m ι Δ) =
      ∫ W, D (W + r • v) ∂law m ι Δ := by
  let U (W : Sample m ι) := W + r • v
  have hm : Measurable U := measurable_id.add_const _
  have hu := (integrable_map_measure hd.aestronglyMeasurable hm.aemeasurable).mpr hi
  have he := integral_map hm.aemeasurable (μ := law m ι Δ) hd.aestronglyMeasurable
  unfold U at hu he
  have hv := (continuous_exponent Δ v r).measurable
  rw [map_add hΔ v r] at hu he
  refine ⟨weighted_integrable hv hu, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hv.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using he

def ShiftBound (v : Sample m ι) (L : ℝ) (D F : Sample m ι → ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝 0, ∀ W, D (W + r • v) ≤ Real.exp (L*|r|) * D W + |r| * F W

theorem ShiftBound.exponential (h : ShiftBound v L D F)
    (hΔ : 0 < Δ) (hd : Measurable D) (h₀ : ∀ W, 0 ≤ D W)
    (hD : Integrable D (law m ι Δ)) (hF : Integrable F (law m ι Δ)) :
    ∀ᶠ r : ℝ in 𝓝 0,
      Integrable (fun W => Real.exp (exponent Δ v r W) * D W) (law m ι Δ) ∧
      (∫ W, Real.exp (exponent Δ v r W) * D W ∂law m ι Δ) ≤
        Real.exp (L*|r|) * (∫ W, D W ∂law m ι Δ) + |r| * ∫ W, F W ∂law m ι Δ := by
  filter_upwards [h] with r hr
  have hu := (hD.const_mul (Real.exp (L*|r|))).add (hF.const_mul |r|)
  have hi : Integrable (fun W => D (W + r • v)) (law m ι Δ) := by
    refine hu.mono' (hd.comp (measurable_id.add_const _)).aestronglyMeasurable
      (ae_of_all _ fun W => ?_)
    rw [Real.norm_of_nonneg (h₀ _)]
    exact hr W
  obtain ⟨hv,he⟩ := change hΔ v r hd hi
  refine ⟨hv, he.le.trans ((integral_mono hi hu hr).trans_eq ?_)⟩
  erw [integral_add (hD.const_mul _) (hF.const_mul _), integral_const_mul,integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
