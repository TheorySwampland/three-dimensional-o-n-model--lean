module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Draw.Square
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! Integrate the private-letter error on the coupling of the magnetic law with its draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Reference Letter.Packet.Field MeasureTheory ProbabilityTheory Finset Filter
open StatisticalMechanics (move)
open scoped Classical NNReal ProbabilityTheory

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n : ℕ} {I : Type*} [Fintype I]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A Lipschitz test of the weighted letter sum has the same expectation
as the test of the conditional mean sum up to the root-sum-square private error. -/
theorem draw_lipschitz (μ : FieldLaw 2) (W : Reader A) (q : Letters A)
    (hdraw : W.sensor.draw μ = q) (x : I → Site)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box n)) (move (x j) (box n)))
    (f : I → (↥(box n) → A) → ℝ) {L : ℝ≥0} {ψ : ℝ → V} (hψ : LipschitzWith L ψ) :
    ‖(∫ σ, ψ (∑ i, f i (fun j => σ (x i + j.val))) ∂q.toMeasure) -
      (∫ ω, ψ (∑ i, mean W n (f i) (Meet.Restart.shift (x i) ω)) ∂μ.toMeasure)‖ ≤
      (L : ℝ) * √(∑ i, ‖f i‖ ^ 2) := by
  let κ : Kernel (Field 2) (Site → A) := ⟨W.sensor.given, W.sensor.measurable_given⟩
  let _ : IsMarkovKernel κ := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (W.sensor.given ω))⟩
  let ρ := μ.toMeasure ⊗ₘ κ
  have hfmap : ρ.map Prod.fst = μ.toMeasure := Measure.fst_compProd μ.toMeasure κ
  have hsmap : ρ.map Prod.snd = q.toMeasure := by
    rw [show ρ.map Prod.snd = ρ.snd from rfl, Measure.snd_compProd]
    exact congrArg ProbabilityMeasure.toMeasure hdraw
  let F (σ : Site → A) := ∑ i, letter (x i) (f i) σ
  let G (ω : Field 2) := ∑ i, mean W n (f i) (Meet.Restart.shift (x i) ω)
  let R := ∑ i, ‖f i‖
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => letter_measurable _ _
  have hG : Measurable G := Finset.measurable_sum _ fun i _ =>
    (mean_measurable W n (f i)).comp (Meet.Restart.measurable_shift (x i))
  have hFb (σ : Site → A) : ‖F σ‖ ≤ R :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => letter_norm _ _ _)
  have hGb (ω : Field 2) : ‖G ω‖ ≤ R :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => mean_norm_le _ _ _ _)
  let e (p : Field 2 × (Site → A)) := F p.2 - G p.1
  have hem : Measurable e := (hF.comp measurable_snd).sub (hG.comp measurable_fst)
  have he : MemLp e 2 ρ :=
    MemLp.of_bound hem.aestronglyMeasurable (R + R) (.of_forall fun p =>
      (norm_sub_le _ _).trans (add_le_add (hFb p.2) (hGb p.1)))
  have hsq : (∫ p, e p ^ 2 ∂ρ) ≤ ∑ i, ‖f i‖ ^ 2 := by
    rw [Measure.integral_compProd he.integrable_sq]
    change (∫ ω, ∫ σ, e (ω, σ) ^ 2 ∂W.sensor.given ω ∂μ.toMeasure) ≤ _
    have hb :=
      integral_mono_of_nonneg (μ := μ.toMeasure)
        (.of_forall fun ω => integral_nonneg fun σ => sq_nonneg (e (ω, σ)))
        (integrable_const (∑ i, ‖f i‖ ^ 2))
        (.of_forall fun ω => draw_square W x hd f ω)
    simpa only [integral_const, probReal_univ, one_smul] using hb
  have hroot : (∫ p, ‖e p‖ ∂ρ) ≤ √(∑ i, ‖f i‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    refine (StatisticalMechanics.Stiffness.Stem.sq_integral_le he.norm).trans ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hLip (u w : ℝ) : ‖ψ u - ψ w‖ ≤ (L : ℝ) * ‖u - w‖ := by
    simpa only [dist_eq_norm] using hψ.dist_le_mul u w
  have hψb {u : ℝ} (h : ‖u‖ ≤ R) : ‖ψ u‖ ≤ (L : ℝ) * R + ‖ψ 0‖ :=
    (norm_le_norm_sub_add (ψ u) (ψ 0)).trans (add_le_add
      ((hLip u 0).trans (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using h) L.property))
      le_rfl)
  let F' (p : Field 2 × (Site → A)) := ψ (F p.2)
  let G' (p : Field 2 × (Site → A)) := ψ (G p.1)
  have hF' : Integrable F' ρ :=
    Integrable.of_bound (hψ.continuous.comp_aestronglyMeasurable
      (hF.comp measurable_snd).aestronglyMeasurable) _ (.of_forall fun p => hψb (hFb p.2))
  have hG' : Integrable G' ρ :=
    Integrable.of_bound (hψ.continuous.comp_aestronglyMeasurable
      (hG.comp measurable_fst).aestronglyMeasurable) _ (.of_forall fun p => hψb (hGb p.1))
  have hiF : (∫ σ, ψ (F σ) ∂q.toMeasure) = ∫ p, F' p ∂ρ := by
    rw [← hsmap]
    exact integral_map measurable_snd.aemeasurable
      (hψ.continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
  have hiG : (∫ ω, ψ (G ω) ∂μ.toMeasure) = ∫ p, G' p ∂ρ := by
    rw [← hfmap]
    exact integral_map measurable_fst.aemeasurable
      (hψ.continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
  change ‖(∫ σ, ψ (F σ) ∂q.toMeasure) - (∫ ω, ψ (G ω) ∂μ.toMeasure)‖ ≤ _
  rw [hiF, hiG, ← integral_sub hF' hG']
  calc
    _ ≤ ∫ p, ‖F' p - G' p‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (L : ℝ) * ‖e p‖ ∂ρ :=
      integral_mono (hF'.sub hG').norm ((he.norm.integrable (by norm_num)).const_mul _)
        (fun p => hLip (F p.2) (G p.1))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hroot L.property

/-- The characteristic functions agree at unit frequency up to the
same private error. A frequency can be absorbed into the tables. -/
theorem draw_characteristic (μ : FieldLaw 2) (W : Reader A) (q : Letters A)
    (hdraw : W.sensor.draw μ = q) (x : I → Site)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box n)) (move (x j) (box n)))
    (f : I → (↥(box n) → A) → ℝ) :
    ‖(∫ σ, Complex.exp (Complex.I * ((∑ i, f i (fun j => σ (x i + j.val)) : ℝ) : ℂ))
      ∂q.toMeasure) -
      (∫ ω, Complex.exp (Complex.I * ((∑ i, mean W n (f i) (Meet.Restart.shift (x i) ω) : ℝ) : ℂ))
        ∂μ.toMeasure)‖ ≤ √(∑ i, ‖f i‖ ^ 2) := by
  have h : LipschitzWith 1 (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ))) := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    have he : Complex.I * (u : ℂ) = Complex.I * ((u-w : ℝ) : ℂ) + Complex.I * (w : ℂ) := by
      rw [Complex.ofReal_sub, mul_sub, sub_add_cancel]
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]
    rw [he, Complex.exp_add, ← sub_one_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  simpa only [NNReal.coe_one, one_mul] using draw_lipschitz μ W q hdraw x hd f h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
