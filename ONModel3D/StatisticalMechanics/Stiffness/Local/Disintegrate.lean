module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Measure
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Identify
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
import Mathlib.Tactic.Linarith

/-! In a selected state the signs of two orthogonal colours are independent given
the environment, and each colour has the law with positive exterior signs. The
two axes have nonnegative components along the field, or along the mean at zero
field, continuity/scalar-variance/field.md. The statement is an identity of
integrals with an explicit kernel, `Color.quench`, which determines the
conditional expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open Mark (Axes)
open Color (amplitude)
open QuantumFieldTheory.SpinField
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β s H : ℝ} {E : Axes N} {e : Spin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ : SpinConfiguration N}

/-- The axes as unit spins. -/
def axisP (E : Axes N) : Spin N := ⟨E.p, by simp [E.norm_p]⟩

/-- The second axis as a unit spin. -/
def axisQ (E : Axes N) : Spin N := ⟨E.q, by simp [E.norm_q]⟩

theorem sign_mul_abs (b : Bool) (t : ℝ) : |sign b * t| = |t| := by
  rw [abs_mul, Frozen.sign_abs, one_mul]

theorem p_paint_q (E : Axes N) (σ : SpinConfiguration N) (ζ : Site → Bool) (x : Site) :
    ⟪E.p, (Frozen.paint (axisQ E) σ ζ x).val⟫_ℝ = ⟪E.p, (σ x).val⟫_ℝ := by
  have h1 : (Frozen.paint (axisQ E) σ ζ x).val = Sign.foot (axisQ E) (σ x) +
      Sign.height (axisQ E) (Frozen.paint (axisQ E) σ ζ x) • E.q := by
    rw [← Frozen.foot_paint (axisQ E) σ ζ x, Sign.foot]
    exact (sub_add_cancel _ _).symm
  have h2 (w : Spin N) : ⟪E.p, Sign.foot (axisQ E) w⟫_ℝ = ⟪E.p, w.val⟫_ℝ := by
    rw [Sign.foot, inner_sub_right, real_inner_smul_right]
    change _ - _ * ⟪E.p, E.q⟫_ℝ = _
    rw [E.orthogonal, mul_zero, sub_zero]
  rw [h1, inner_add_right, real_inner_smul_right, E.orthogonal, mul_zero, add_zero, h2]

theorem q_paint_q (E : Axes N) (σ : SpinConfiguration N) (ζ : Site → Bool) (x : Site) :
    ⟪E.q, (Frozen.paint (axisQ E) σ ζ x).val⟫_ℝ = |⟪E.q, (σ x).val⟫_ℝ| * sign (ζ x) :=
  Frozen.height_paint (axisQ E) σ ζ x

theorem p_paint_p (E : Axes N) (σ : SpinConfiguration N) (ω : Site → Bool) (x : Site) :
    ⟪E.p, (Frozen.paint (axisP E) σ ω x).val⟫_ℝ = |⟪E.p, (σ x).val⟫_ℝ| * sign (ω x) :=
  Frozen.height_paint (axisP E) σ ω x

theorem q_paint_p (E : Axes N) (σ : SpinConfiguration N) (ω : Site → Bool) (x : Site) :
    ⟪E.q, (Frozen.paint (axisP E) σ ω x).val⟫_ℝ = ⟪E.q, (σ x).val⟫_ℝ :=
  p_paint_q E.swap σ ω x

theorem base_paint_p (E : Axes N) (σ : SpinConfiguration N) (ω : Site → Bool) (x : Site) :
    E.base (Frozen.paint (axisP E) σ ω x).val = E.base (σ x).val := by
  have h1 := Frozen.foot_paint (axisP E) σ ω x
  have h2 (w : Spin N) : E.base w.val = Sign.foot (axisP E) w - ⟪E.q, w.val⟫_ℝ • E.q := rfl
  rw [h2, h2, h1, q_paint_p]

theorem base_paint_q (E : Axes N) (σ : SpinConfiguration N) (ζ : Site → Bool) (x : Site) :
    E.base (Frozen.paint (axisQ E) σ ζ x).val = E.base (σ x).val := by
  rw [← E.swap_base, ← E.swap_base (σ x).val]
  exact base_paint_p E.swap σ ζ x

/-- Painting both colours one after the other. -/
theorem paint_paint (E : Axes N) (σ : SpinConfiguration N) (ω ζ : Site → Bool) :
    Frozen.paint (axisP E) (Frozen.paint (axisQ E) σ ζ) ω = Color.paint E ω ζ (Color.cover E σ) := by
  funext x
  refine E.ext_spin ?_ ?_ ?_
  · rw [base_paint_p, base_paint_q]
    exact ((E.base_join _ _ _).trans (E.base_join _ _ _)).symm
  · rw [p_paint_p, p_paint_q]
    refine Eq.trans ?_ (E.p_join _ _ _).symm
    rw [mul_comm]
    exact congrArg _ (E.p_join _ _ _).symm
  · rw [q_paint_p, q_paint_q]
    refine Eq.trans ?_ (E.q_join _ _ _).symm
    rw [mul_comm]
    exact congrArg _ (E.q_join _ _ _).symm

/-- The conditional expectation in a region is continuous in the environment. -/
theorem continuous_region (u : Spin N) (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Continuous (Frozen.region u β e H Λ F) := by
  have ha (x : Site) : Continuous fun σ : SpinConfiguration N => Frozen.amplitude u σ x :=
    ((Critical.Replacement.continuous_height u).comp (continuous_apply x)).abs
  have he (ω : Site → Bool) : Continuous fun σ : SpinConfiguration N =>
      Real.exp (Frozen.energy Λ (Frozen.bond β (Frozen.amplitude u σ))
        (Frozen.site (H * ⟪e.val, u.val⟫_ℝ) (Frozen.amplitude u σ)) ω) := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · exact continuous_finsetSum _ fun d _ =>
        (continuous_const.mul ((ha _).mul (ha _))).mul continuous_const
    · exact continuous_finsetSum _ fun x _ => (continuous_const.mul (ha x)).mul continuous_const
  have hp (ω : Site → Bool) : Continuous fun σ : SpinConfiguration N => F (Frozen.paint u σ ω) :=
    hF.comp ((Frozen.continuous_paint u).comp (continuous_id.prodMk continuous_const))
  have h : Frozen.region u β e H Λ F = fun σ => (∑ b : ↥Λ → Bool,
      F (Frozen.paint u σ (Frozen.merge (fun _ => true) b)) *
        Real.exp (Frozen.energy Λ (Frozen.bond β (Frozen.amplitude u σ))
          (Frozen.site (H * ⟪e.val, u.val⟫_ℝ) (Frozen.amplitude u σ))
            (Frozen.merge (fun _ => true) b))) /
      Frozen.partition Λ (Frozen.bond β (Frozen.amplitude u σ))
        (Frozen.site (H * ⟪e.val, u.val⟫_ℝ) (Frozen.amplitude u σ)) fun _ => true := by
    funext σ
    rw [Frozen.region, Frozen.plus, Frozen.sample_eq]
  rw [h]
  exact (continuous_finsetSum _ fun b _ => (hp _).mul (he _)).div
    (continuous_finsetSum _ fun b _ => he _) fun σ => (Frozen.partition_pos _ _ _ _).ne'

theorem amplitude_paint_q (E : Axes N) (σ : SpinConfiguration N) (ζ : Site → Bool) :
    Frozen.amplitude (axisP E) (Frozen.paint (axisQ E) σ ζ) = amplitude E.p σ :=
  funext fun x => congrArg abs (p_paint_q E σ ζ x)

/-- Painting the second colour first, a region of the first colour is read at
the original environment. -/
theorem region_paint_q (hsp : H * ⟪e.val, E.p⟫_ℝ = s) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) (ζ : Site → Bool) :
    Frozen.region (axisP E) β e H Λ F (Frozen.paint (axisQ E) σ ζ) =
      Frozen.plus Λ (Frozen.bond β (amplitude E.p σ)) (Frozen.site s (amplitude E.p σ))
        fun ω => F (Color.paint E ω ζ (Color.cover E σ)) := by
  have h : H * ⟪e.val, (axisP E).val⟫_ℝ = s := hsp
  rw [Frozen.region, amplitude_paint_q, h]
  exact congrArg _ (funext fun ω => by rw [paint_paint])

/-- The identity for one colour with the axis given as a vector. -/
theorem integral_frozen_q (hν : Frozen.IsSelectedState β e H ν) (hβ : 0 < β)
    (hq : 0 ≤ ⟪e.val, E.q⟫_ℝ) (hsq : H * ⟪e.val, E.q⟫_ℝ = s) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : ∫ σ, F σ ∂ν.toMeasure =
      ∫ σ, ∫ ζ, F (Frozen.paint (axisQ E) σ ζ)
        ∂(Frozen.law β s (amplitude E.q σ)).toMeasure ∂ν.toMeasure := by
  have h := hν.integral_frozen hβ (axisQ E) hq hF
  have h' : H * ⟪e.val, (axisQ E).val⟫_ℝ = s := hsq
  rw [h'] at h
  exact h

theorem measurable_frozen_q (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : Measurable fun σ => ∫ ζ, F (Frozen.paint (axisQ E) σ ζ)
      ∂(Frozen.law β s (amplitude E.q σ)).toMeasure := by
  let W : (SpinConfiguration N) → ProbabilityMeasure (Site → Bool) :=
    fun σ => Frozen.law β s (amplitude E.q σ)
  have hc : Continuous fun p : SpinConfiguration N × (Site → Bool) =>
      F (Frozen.paint (axisQ E) p.1 p.2) := hF.comp (Frozen.continuous_paint (axisQ E))
  have hs (σ : SpinConfiguration N) : Continuous fun ζ => F (Frozen.paint (axisQ E) σ ζ) :=
    hc.comp (continuous_const.prodMk continuous_id)
  refine measurable_of_tendsto_metrizable (f := fun n σ => Frozen.plus (box n)
      (Frozen.bond β (amplitude E.q σ)) (Frozen.site s (amplitude E.q σ))
        fun ζ => F (Frozen.paint (axisQ E) σ ζ)) (fun n => ?_)
    (tendsto_pi_nhds.mpr fun σ => (Frozen.tendsto_plus
      (Frozen.bond_nonneg hβ (amplitude_nonneg _ _)) _ (hs σ)).comp
        Critical.Replacement.tendsto_box)
  refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ ?_
  · exact (hc.comp (continuous_id.prodMk continuous_const)).measurable
  · exact Frozen.measurable_chance
      (fun _ => ((measurable_amplitude E.q _).mul (measurable_amplitude E.q _)).const_mul _)
      (fun x => (measurable_amplitude E.q x).const_mul _) _ _ b

/-- Conditional independence of the two colours given the environment. -/
theorem disintegrates (hν : Frozen.IsSelectedState β e H ν) (hβ : 0 < β)
    (hp : 0 ≤ ⟪e.val, E.p⟫_ℝ) (hq : 0 ≤ ⟪e.val, E.q⟫_ℝ) (hsp : H * ⟪e.val, E.p⟫_ℝ = s)
    (hsq : H * ⟪e.val, E.q⟫_ℝ = s) : Color.Disintegrates β s E ν := by
  intro F hF
  let F' : C(SpinConfiguration N, ℝ) := ⟨F, hF⟩
  obtain ⟨G, hGe⟩ : ∃ G : ℕ → SpinConfiguration N → ℝ,
      ∀ n, G n = Frozen.region (axisP E) β e H (box n) F := ⟨_, fun _ => rfl⟩
  let P (σ : SpinConfiguration N) := Frozen.law β s (amplitude E.p σ)
  let Q (σ : SpinConfiguration N) := Frozen.law β s (amplitude E.q σ)
  have hG (n : ℕ) : Continuous (G n) := by
    rw [hGe]
    exact continuous_region (axisP E) β e H (box n) hF
  have h1 : Tendsto (fun n => ∫ σ, G n σ ∂ν.toMeasure) atTop (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
    have h := Frozen.tendsto_integral_region (axisP E) hβ.le e H ν F'
    rw [hν.replaced_eq hβ (axisP E) hp] at h
    simp only [hGe]
    exact h
  have hbound (n : ℕ) (σ : SpinConfiguration N) : |G n σ| ≤ ‖F'‖ := by
    rw [hGe]
    exact Frozen.abs_region_le (axisP E) β e H (box n) F' σ
  have hpq (σ : SpinConfiguration N) : Continuous fun p : Tables =>
      F (Color.paint E p.1 p.2 (Color.cover E σ)) := by
    have h3 : Continuous fun p : Tables => (p.1, p.2, Color.cover E σ) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have h4 := (Color.continuous_paint E).comp h3
    exact hF.comp h4
  have hlim (σ : SpinConfiguration N) (ζ : Site → Bool) :
      Tendsto (fun n => G n (Frozen.paint (axisQ E) σ ζ)) atTop
        (𝓝 (∫ ω, F (Color.paint E ω ζ (Color.cover E σ)) ∂(P σ).toMeasure)) := by
    have h := (Frozen.tendsto_plus (Frozen.bond_nonneg hβ.le (amplitude_nonneg E.p σ))
      (Frozen.site s (amplitude E.p σ)) (F := fun ω => F (Color.paint E ω ζ (Color.cover E σ)))
        ((hpq σ).comp (continuous_id.prodMk continuous_const))).comp
          Critical.Replacement.tendsto_box
    refine h.congr fun n => ?_
    rw [hGe, region_paint_q hsp (box n) F σ ζ]
    rfl
  have hin (σ : SpinConfiguration N) :
      Tendsto (fun n => ∫ ζ, G n (Frozen.paint (axisQ E) σ ζ) ∂(Q σ).toMeasure) atTop
        (𝓝 (Color.quench β s E F σ)) := by
    have hm (n : ℕ) : Continuous fun ζ => G n (Frozen.paint (axisQ E) σ ζ) :=
      (hG n).comp (Frozen.continuous_paint_right (axisQ E) σ)
    have h := tendsto_integral_of_dominated_convergence (μ := (Q σ).toMeasure) (fun _ => ‖F'‖)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ζ => hbound n _) (ae_of_all _ fun ζ => hlim σ ζ)
    have hi : Integrable (fun p : Tables => F (Color.paint E p.1 p.2 (Color.cover E σ)))
        ((P σ).toMeasure.prod (Q σ).toMeasure) :=
      (hpq σ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have e1 : Color.quench β s E F σ = ∫ ζ, ∫ ω, F (Color.paint E ω ζ (Color.cover E σ))
        ∂(P σ).toMeasure ∂(Q σ).toMeasure := integral_integral_swap hi
    rw [e1]
    exact h
  have h3 := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure) (fun _ => ‖F'‖)
    (fun n => (measurable_frozen_q hβ.le s E (hG n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun σ => abs_integral_le fun ζ => hbound n _)
    (ae_of_all _ hin)
  exact tendsto_nhds_unique (h1.congr fun n => integral_frozen_q hν hβ hq hsq (hG n)) h3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
