module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tag

/-! Split the normalized positive preparation according to the
outcomes of an ordinary randomized angular report. The comparison
required of a single cell is the weighted conditional independence
error for that outcome and that preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}
  {H J K : ι → Set Site}
  {P : ι → Pair}

def unitSource (p : Pair) (σ : Spin) := p.source σ / (‖p.X * p.Y‖ + 1)

def sourceScale (p : Pair) := ((fieldMeasure p).mass:ℝ)⁻¹ * (‖p.X * p.Y‖ + 1)

theorem unit_valid (p : Pair) : Valid (unitSource p) := by
  have hc : 0 < ‖p.X * p.Y‖ + 1 := by positivity
  refine ⟨p.source_measurable.div_const _,fun σ => ⟨div_nonneg (p.source_nonneg σ) hc.le,
    (div_le_one hc).mpr ?_⟩⟩
  exact (le_abs_self _).trans ((show |p.source σ| ≤ ‖p.X * p.Y‖ from
    (p.X * p.Y).norm_coe_le_norm σ).trans (le_add_of_nonneg_right zero_le_one))

theorem normalized_source {p : Pair} (hm : 0 < ((fieldMeasure p).mass:ℝ)) (Z : Reading) :
    (∫ σ, Z σ ∂(normalizedLaw (fieldMeasure p)).toMeasure) =
      sourceScale p * (∫ σ, unitSource p σ * Z σ ∂vacuum) := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  rw [normalizedLaw,(fieldMeasure p).toMeasure_normalize_eq_of_ne_zero (mass_positive hm),
    integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_inv,smul_eq_mul,sourceScale,mul_assoc]
  refine congrArg (((fieldMeasure p).mass:ℝ)⁻¹ * ·) ?_
  change (∫ σ, Z σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (p.source_nonneg _),smul_eq_mul,unitSource,
    ← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem report_subdensity {p : Pair} (hm : 0 < ((fieldMeasure p).mass:ℝ))
    {Z : Reading} (hz : Valid Z) :
    Subdensity (normalizedLaw (fieldMeasure p)).toMeasure (sourceScale p)
      (fun σ => unitSource p σ * Z σ) := by
  have hc : 0 < sourceScale p := by unfold sourceScale; positivity
  have hv := unit_valid p
  refine ⟨hc,hv.mul hz,fun Y hy => ?_⟩
  rw [normalized_source hm Y]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (((hv.mul hz).mul hy).int vacuum) ((hv.mul hy).int vacuum) fun σ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hv.2 σ).1 (hz.2 σ).2)
    (hy.2 σ).1

def Trial (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (L B K D : ι → Set Site) (P : ι → Pair) : Prop :=
  ∀ ε > (0:ℝ), ∃ (r : ℕ) (Z : Fin r → ι → Reading),
    (∀ k i, Valid (Z k i)) ∧ (∀ i σ, ∑ k, Z k i σ = 1) ∧
    (∀ k, InnerDensity h l j t L (sourceScale ∘ P)
      (fun i σ => unitSource (P i) σ * Z k i σ)) ∧
    ∀ᶠ i in l, ∀ X : Reading, Valid X → DependsOn X (D i) →
      (∑ k, |(∫ σ, Z k i σ * X σ ∂(normalizedLaw (fieldMeasure (P i))).toMeasure) -
        sourceScale (P i) * ∫ σ, report (L i) (B i) (K i)
          (fun τ => unitSource (P i) τ * Z k i τ) X σ ∂vacuum|) < ε

theorem Trial.reported (ht : Trial h l j t L B K D P)
    (hm : ∀ᶠ i in l, 0 < ((fieldMeasure (P i)).mass:ℝ)) :
    Reported h l j t L B K D (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  intro ε hε
  obtain ⟨r,Z,hz,ho,hs,he⟩ := ht _ hε
  refine ⟨r,fun _ => sourceScale ∘ P,fun k i σ => unitSource (P i) σ * Z k i σ,
    fun k => ⟨fun i => (unit_valid (P i)).mul (hz k i),
      hm.mono fun i hi => report_subdensity hi (hz k i),hs k⟩,?_⟩
  filter_upwards [he] with i hi X hx hd
  have hu (μ : Measure Spin) [IsFiniteMeasure μ] :
      (∫ σ, X σ ∂μ) = ∑ k, ∫ σ, Z k i σ * X σ ∂μ := by
    rw [← integral_finsetSum _ fun k _ => ((hz k i).mul hx).int μ]
    exact integral_congr_ae (.of_forall fun σ => by
      simp only [← Finset.sum_mul,ho,one_mul])
  rw [hu,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans_lt (hi X hx hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
