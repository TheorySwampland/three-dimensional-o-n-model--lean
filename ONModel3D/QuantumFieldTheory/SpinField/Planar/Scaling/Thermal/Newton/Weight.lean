module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Independence
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment
import NonzeroQFT.MomentBound
import NonzeroQFT.MomentTruncation

/-! The source strength is fixed before taking the mesh limit. A fourth
exponential moment and two eighth moments bound the square of the
transverse observable uniformly over temperatures and mesh sizes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

private theorem weight_bound (f g : RealTest) (t : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ β j, (∫ ω, weight f g t ω ^ m ∂(row β j).toMeasure) ≤ C := by
  refine ⟨Real.exp ((((m : ℝ) * t) * (envelopeConstant * testSize (f + g))) ^ 2), ?_⟩
  intro β j
  have hi := input β
  have hF := isLatticeField (N := 2) (varianceUnit _ hi.positive.twoPoint_nonneg)
  have hp : Continuous (fun ω => weight f g t ω ^ m) := (weight_continuous f g t).pow m
  rw [row, ProbabilityMeasure.toMeasure_map, integral_map
    (hF (Decay.Flat.mesh j)).1.aemeasurable
    hp.aestronglyMeasurable]
  simp only [weight, ← Real.exp_natCast_mul, ← mul_assoc (m : ℝ) t]
  exact hi.pressure.integral_exp_le_sq hi.reflected.stationary hF _ 0 (f + g) _

private theorem eighth_bound (f : RealTest) :
    ∃ C : ℝ, ∀ β j, (∫ ω, ω (componentTest 1 f) ^ 8 ∂(row β j).toMeasure) ≤ C := by
  refine ⟨2 * (4 * Real.exp 1 * (4 : ℕ)) ^ 4 * (envelopeConstant * testSize f) ^ 8, ?_⟩
  intro β j
  have hi := input β
  have hF := isLatticeField (N := 2) (varianceUnit _ hi.positive.twoPoint_nonneg)
  rw [row, hF.power_integral]
  exact hi.pressure.even_le hi.reflected.stationary hF _ 1 f 4

private theorem tilted_bound (f g : RealTest) (t : ℝ) :
    ∃ C : ℝ, ∀ β j, (∫ ω, tilted f g t ω ^ 2 ∂(row β j).toMeasure) ≤ C := by
  obtain ⟨A,ha⟩ := weight_bound f g t 4
  obtain ⟨B,hb⟩ := eighth_bound f
  obtain ⟨C,hc⟩ := eighth_bound g
  refine ⟨A + (B + C), ?_⟩
  intro β j
  have hi {G : Field 2 → ℝ} (h : Continuous G) : Integrable G (row β j).toMeasure :=
    (isLatticeField _).integrable _ _ h
  have hw : Integrable (fun ω => weight f g t ω ^ 4) (row β j).toMeasure :=
    hi ((weight_continuous f g t).pow 4)
  have hf : Integrable (fun ω => ω (componentTest 1 f) ^ 8) (row β j).toMeasure :=
    hi ((continuous_eval_const (componentTest 1 f)).pow 8)
  have hg : Integrable (fun ω => ω (componentTest 1 g) ^ 8) (row β j).toMeasure :=
    hi ((continuous_eval_const (componentTest 1 g)).pow 8)
  have hfg : Integrable (fun ω => ω (componentTest 1 f) ^ 8 +
      ω (componentTest 1 g) ^ 8) (row β j).toMeasure := hf.add hg
  have hle := add_le_add (ha β j) (add_le_add (hb β j) (hc β j))
  rw [← integral_add hf hg, ← integral_add hw hfg] at hle
  refine le_trans (integral_mono (hi ((tilted_continuous f g t).pow 2))
    (hw.add hfg) ?_) hle
  intro ω
  have haux (a b c : ℝ) : (a * (b * c)) ^ 2 ≤ a ^ 4 + (b ^ 8 + c ^ 8) := by
    nlinarith [sq_nonneg (a ^ 2 - (b * c) ^ 2), sq_nonneg (b ^ 4 - c ^ 4),
      sq_nonneg (a ^ 2), sq_nonneg (b ^ 4), sq_nonneg (c ^ 4)]
  exact haux _ _ _

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

private theorem integral_limit (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    {G : Field 2 → ℝ} (hG : Continuous G)
    (hc : ∃ C : ℝ, ∀ β j, (∫ ω, G ω ^ 2 ∂(row β j).toMeasure) ≤ C) :
    Integrable G P.toMeasure ∧
      Tendsto (fun i => ∫ ω, G ω ∂(row (b i) (u i)).toMeasure) atTop
        (𝓝 (∫ ω, G ω ∂P.toMeasure)) := by
  obtain ⟨C,hc⟩ := hc
  have hi (i : ℕ) : Integrable (fun ω => G ω ^ 2) (row (b i) (u i)).toMeasure :=
    (isLatticeField _).integrable _ _ (hG.pow 2)
  have h := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto hl.1 hG hi
    (fun i => hc (b i) (u i))
  exact ⟨((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mpr h.1).integrable
    (by norm_num), NonzeroQFT.tendsto_integral_of_sq_bounds hl.1 hG h
      (fun i => ⟨hi i, hc _ _⟩)⟩

/-- A uniform bound on the transverse response passes to the limit
without any uniformity in the strength of the applied source. -/
theorem covariance_le {D : ℝ} (h : InWindow D P) (hn : Newton P)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    {f g : RealTest} {t C : ℝ}
    (hb : ∃ᶠ i in atTop, t ^ 2 * (∫ ω, tilted f g t ω ∂(row (b i) (u i)).toMeasure) ≤
      C * (∫ ω, weight f g t ω ∂(row (b i) (u i)).toMeasure)) :
    t ^ 2 * (∫ ω, ω (componentTest 1 f) * ω (componentTest 1 g) ∂P.toMeasure) ≤ C := by
  obtain ⟨hw,hw'⟩ := integral_limit hl (weight_continuous f g t) (weight_bound f g t 2)
  have ht := (integral_limit hl (tilted_continuous f g t) (tilted_bound f g t)).2
  have he := le_of_tendsto_of_tendsto_of_frequently (ht.const_mul (t ^ 2)) (hw'.const_mul C) hb
  rw [split h hn, mul_comm (∫ ω, weight f g t ω ∂P.toMeasure), ← mul_assoc] at he
  exact le_of_mul_le_mul_right he (integral_exp_pos hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton
