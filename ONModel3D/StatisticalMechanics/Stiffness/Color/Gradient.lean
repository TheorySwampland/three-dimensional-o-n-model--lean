module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Transport
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The transport of a finite source extends from smooth local functions to all
functions of the environment with integrable gradient, since the velocities are
bounded, continuity/scalar-variance/transport.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open Mark (Axes)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S Q : Finset Site} {d : Site → ℝ} {x : Site}
  {G : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}

theorem integrable_covered (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hF : ContinuousOn F (covered E)) :
    Integrable F (shade E ν).toMeasure := by
  refine (integrable_spin (continuous_comp_cover hF)).congr ?_
  filter_upwards [Walk.ae_shade_covered E ν] with η hη
  rw [cover_of_mem hη]

/-- A bounded factor in the difference of two integrals. -/
theorem abs_integral_mul_sub_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {v F F' : Ω → ℝ}
    {C : ℝ} (hv : AEStronglyMeasurable v ρ) (hb : ∀ σ, |v σ| ≤ C) (hF : Integrable F ρ)
    (hF' : Integrable F' ρ) : |∫ σ, v σ * F σ ∂ρ - ∫ σ, v σ * F' σ ∂ρ| ≤
      C * (∫⁻ σ, ‖F σ - F' σ‖ₑ ∂ρ).toReal := by
  have h1 := (hF.sub hF').aestronglyMeasurable
  have h2 := integral_norm_eq_lintegral_eNorm h1
  simp only [Pi.sub_apply] at h2
  rw [← integral_sub (hF.bdd_mul hv (.of_forall hb)) (hF'.bdd_mul hv (.of_forall hb)), ← h2,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun σ => v σ * F σ - v σ * F' σ)
    (g := fun σ => C * ‖F σ - F' σ‖) ((hF.sub hF').norm.const_mul C) (.of_forall fun σ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb σ) (norm_nonneg _)

theorem HasGradient.integrable (h : HasGradient E ν G D) :
    Integrable G (shade E ν).toMeasure ∧ ∀ x, Integrable (D x) (shade E ν).toMeasure := by
  obtain ⟨S, G', D', hG, h1, h2⟩ := h.approximate 1 one_pos
  have key {F F' : SpinConfiguration N → ℝ} (hF : AEStronglyMeasurable F (shade E ν).toMeasure)
      (hF' : Integrable F' (shade E ν).toMeasure)
      (h : ∫⁻ η, ‖F η - F' η‖ₑ ∂(shade E ν).toMeasure ≤ 1) :
      Integrable F (shade E ν).toMeasure := by
    have h3 : Integrable (fun η => F η - F' η) (shade E ν).toMeasure :=
      ⟨hF.sub hF'.aestronglyMeasurable, h.trans_lt ENNReal.one_lt_top⟩
    exact (h3.add hF').congr (.of_forall fun η => sub_add_cancel _ _)
  exact ⟨key h.measurable (integrable_covered ν hG.continuous) h1, fun x =>
    key (h.measurable_deriv x) (integrable_covered ν (hG.continuous_deriv x))
      ((le_tsum _ x).trans h2)⟩

/-- The transport identity extends to functions with integrable gradient. -/
theorem HasGradient.transport (hβ : 0 ≤ β) (hs : 0 ≤ s) (Q : Finset Site) (d : Site → ℝ)
    (hsm : ∀ S G D, IsSmooth E S G D →
      ∑ x ∈ S, ∫ σ, velocity β s E Q d x σ * D x (cover E σ) ∂ν.toMeasure =
        ∫ σ, G (cover E σ) * difference E Q d σ ∂ν.toMeasure) (h : HasGradient E ν G D) :
    Summable (fun x => ∫ η, velocity β s E Q d x η * D x η ∂(shade E ν).toMeasure) ∧
      ∑' x, ∫ η, velocity β s E Q d x η * D x η ∂(shade E ν).toMeasure =
        ∫ σ, G (cover E σ) * difference E Q d σ ∂ν.toMeasure := by
  let C := ∑ y ∈ Q, |d y|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let A (D : Site → SpinConfiguration N → ℝ) (x : Site) : ℝ :=
    ∫ η, velocity β s E Q d x η * D x η ∂(shade E ν).toMeasure
  have hv (x : Site) := (measurable_velocity hβ hs E Q d x).aestronglyMeasurable
    (μ := (shade E ν).toMeasure)
  have key (ε : ℝ) (hε : 0 < ε) : ∃ A' : Site → ℝ, Summable A' ∧
      (∃ δ : Site → ℝ, Summable δ ∧ (∀ x, |A D x - A' x| ≤ C * δ x) ∧ ∑' x, δ x ≤ ε) ∧
        |∑' x, A' x - ∫ σ, G (cover E σ) * difference E Q d σ ∂ν.toMeasure| ≤ 2 * C * ε := by
    obtain ⟨S, G', D', hG, h1, h2⟩ := h.approximate (.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have h0 (x : Site) (hx : x ∉ S) : A D' x = 0 := by
      simp only [A, hG.outside x hx, mul_zero, integral_zero]
    have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    refine ⟨A D', summable_of_ne_finset_zero h0,
      ⟨fun x => (∫⁻ η, ‖D x η - D' x η‖ₑ ∂(shade E ν).toMeasure).toReal,
        ENNReal.summable_toReal ht, fun x => abs_integral_mul_sub_le (hv x)
          (abs_velocity_le hβ hs E Q d x) (h.integrable.2 x)
            (integrable_covered ν (hG.continuous_deriv x)), ?_⟩, ?_⟩
    · rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht)]
      exact ENNReal.toReal_le_of_le_ofReal hε.le h2
    · have h3 : ∑' x, A D' x = ∫ σ, G' (cover E σ) * difference E Q d σ ∂ν.toMeasure := by
        rw [tsum_eq_sum h0, ← hsm S G' D' hG]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine (integral_shade E ν ((integrable_covered ν (hG.continuous_deriv x)).bdd_mul (hv x)
          (.of_forall (abs_velocity_le hβ hs E Q d x))).aestronglyMeasurable).trans ?_
        simp only [velocity_cover]
      have hm := (continuous_cover (N := N) E).measurable.aemeasurable (μ := ν.toMeasure)
      have hc {F : SpinConfiguration N → ℝ} (hF : Integrable F (shade E ν).toMeasure) :
          Integrable (fun σ => F (cover E σ)) ν.toMeasure :=
        (integrable_map_measure hF.aestronglyMeasurable hm).mp hF
      have h4 := abs_integral_mul_sub_le (continuous_difference E Q d).aestronglyMeasurable
        (abs_difference_le E Q d) (hc (integrable_covered ν hG.continuous)) (hc h.integrable.1)
      have h5 : ∫⁻ σ, ‖G' (cover E σ) - G (cover E σ)‖ₑ ∂ν.toMeasure ≤ .ofReal ε := by
        refine Eq.trans_le ?_ h1
        refine Eq.trans ?_ (lintegral_map' (f := fun η => ‖G η - G' η‖ₑ)
          ((h.integrable.1.sub (integrable_covered ν hG.continuous)).aestronglyMeasurable.eNorm)
            hm).symm
        exact lintegral_congr fun σ => by rw [← eNorm_neg, neg_sub]
      rw [h3]
      simp only [mul_comm (G' _), mul_comm (G _)]
      exact h4.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hε.le h5)
        (mul_nonneg zero_le_two hC))
  have hsum : Summable (A D) := by
    obtain ⟨A', h1, ⟨δ, h2, h3, _⟩, _⟩ := key 1 one_pos
    refine (h1.add (Summable.of_norm_bounded (h2.mul_left C) h3)).congr fun x => ?_
    ring
  refine ⟨hsum, eq_of_abs_sub_le_all fun ε hε => ?_⟩
  obtain ⟨A', h1, ⟨δ, h2, h3, h4⟩, h5⟩ := key (ε / (3 * (C + 1))) (by positivity)
  have h6 : |∑' x, A D x - ∑' x, A' x| ≤ C * (ε / (3 * (C + 1))) := by
    rw [← hsum.tsum_sub h1]
    refine (tsum_of_norm_bounded (f := fun x => A D x - A' x) (h2.mul_left C).hasSum h3).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h4 hC
  have h7 : 3 * C * (ε / (3 * (C + 1))) ≤ ε := by
    have e : 3 * C * (ε / (3 * (C + 1))) = C / (C + 1) * ε := by field_simp
    rw [e]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (by linarith))
  refine (abs_sub_le _ (∑' x, A' x) _).trans ?_
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
