module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Law
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Changing the amplitude at one site multiplies the law of the signs by a local
factor. The mean signs and the two-point functions are therefore smooth in each
amplitude, for every environment, continuity/road.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open scoped Topology

variable {β s : ℝ} {a : Site → ℝ} {Λ : Finset Site} {x y : Site} {t : ℝ}
  {F : (Site → Bool) → ℝ}

/-- The derivative of the energy of the signs in the amplitude at x. -/
def torque (β s : ℝ) (a : Site → ℝ) (x : Site) (ω : Site → Bool) : ℝ :=
  sign (ω x) * (s + β * ∑ z ∈ adjacent x, a z * sign (ω z))

theorem continuous_torque (β s : ℝ) (a : Site → ℝ) (x : Site) : Continuous (torque β s a x) :=
  (Frozen.continuous_sign x).mul (continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun z _ => continuous_const.mul (Frozen.continuous_sign z))))

theorem abs_torque_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x : Site)
    (ω : Site → Bool) : |torque β s a x ω| ≤ s + β * ∑ z ∈ adjacent x, a z := by
  rw [torque, abs_mul, Frozen.sign_abs, one_mul]
  refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg hs).le ?_)
  rw [abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun z _ => ?_)) hβ
  rw [abs_mul, Frozen.sign_abs, mul_one, abs_of_nonneg (ha z)]

theorem update_nonneg (ha : ∀ x, 0 ≤ a x) (ht : 0 ≤ t) (z : Site) : 0 ≤ update a x t z := by
  by_cases h : z = x
  · subst h
    simpa using ht
  · simpa [h] using ha z

theorem torque_update (β s : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) :
    torque β s (update a x t) x = torque β s a x := by
  funext ω
  refine congrArg (fun r : ℝ => sign (ω x) * (s + β * r)) (Finset.sum_congr rfl fun z hz => ?_)
  rw [update_of_ne]
  rintro rfl
  exact Directional.not_adjacent _ hz

theorem energy_update (hx : x ∈ Λ) (β s : ℝ) (a : Site → ℝ) (t : ℝ) (ω : Site → Bool) :
    Frozen.energy Λ (Frozen.bond β (update a x t)) (Frozen.site s (update a x t)) ω =
      Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a) ω + (t - a x) * torque β s a x ω := by
  let b := update a x t
  have hb (z : Site) (h : z ≠ x) : b z = a z := update_of_ne h _ _
  have hbx : b x = t := update_self _ _ _
  let g (y z : Site) : ℝ := β * (b y * b z - a y * a z) * (sign (ω y) * sign (ω z))
  have h1 : ∑ e ∈ incidentBonds Λ, Frozen.bond β b e * (sign (ω e.1) * sign (ω (target e))) =
      ∑ e ∈ incidentBonds Λ, Frozen.bond β a e * (sign (ω e.1) * sign (ω (target e))) +
        ∑ e ∈ incidentBonds Λ, g e.1 (target e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Frozen.bond, g]
    ring
  have h2 : ∑ e ∈ incidentBonds Λ, g e.1 (target e) =
      ∑ e ∈ incidentBonds {x}, g e.1 (target e) := by
    symm
    refine Finset.sum_subset (incident_mono (Finset.singleton_subset_iff.mpr hx)) fun e _ he => ?_
    rw [mem_incident, Finset.mem_singleton, Finset.mem_singleton, not_or] at he
    simp only [g, hb _ he.1, hb _ he.2, sub_self, mul_zero, zero_mul]
  have h3 : (adjacent x).filter (· ∈ ({x} : Finset Site)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y hy h =>
      Directional.not_adjacent x (Finset.mem_singleton.mp h ▸ hy)
  have h4 : adjacent x \ {x} = adjacent x := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem (Directional.not_adjacent x)]
  have h5 : ∑ e ∈ incidentBonds {x}, g e.1 (target e) =
      (t - a x) * (sign (ω x) * (β * ∑ z ∈ adjacent x, a z * sign (ω z))) := by
    rw [sum_incident {x} (g := g) fun y z => by simp only [g]; ring, Finset.sum_singleton,
      Finset.sum_singleton, h3, h4, Finset.sum_empty, zero_div, zero_add]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z ≠ x := by
      rintro rfl
      exact Directional.not_adjacent _ hz
    simp only [g, hb z hz', hbx]
    ring
  have h6 : ∑ y ∈ Λ, Frozen.site s b y * sign (ω y) =
      ∑ y ∈ Λ, Frozen.site s a y * sign (ω y) + (t - a x) * (sign (ω x) * s) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · simp only [Frozen.site, hbx]
      ring
    · intro y _ hy
      simp only [Frozen.site, hb y hy, sub_self]
    · exact fun h => (h hx).elim
  change _ + _ = _
  rw [h1, h2, h5, h6, Frozen.energy, torque]
  ring

/-- The tilt of the law of the signs under a change of one amplitude. -/
theorem integral_update (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (x : Site) (ht : 0 ≤ t)
    (hF : Continuous F) :
    ∫ ω, F ω ∂(Frozen.law β s (update a x t)).toMeasure =
      (∫ ω, F ω * Real.exp ((t - a x) * torque β s a x ω) ∂(Frozen.law β s a).toMeasure) /
        ∫ ω, Real.exp ((t - a x) * torque β s a x ω) ∂(Frozen.law β s a).toMeasure := by
  have hE : Continuous fun ω => Real.exp ((t - a x) * torque β s a x ω) :=
    (continuous_const.mul (continuous_torque β s a x)).rexp
  have hpos : 0 < ∫ ω, Real.exp ((t - a x) * torque β s a x ω) ∂(Frozen.law β s a).toMeasure :=
    integral_exp_pos (integrable_law β s a hE)
  refine tendsto_nhds_unique (tendsto_plusBox hβ (update_nonneg ha ht) s hF)
    (((tendsto_plusBox hβ ha s (hF.mul hE)).div (tendsto_plusBox hβ ha s hE) hpos.ne').congr' ?_)
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (Finset.mem_singleton_self x)
  have h1 (G : (Site → Bool) → ℝ) : plusBox β s a Λ G = (∑ b : ↥Λ → Bool,
      G (Frozen.merge (fun _ => true) b) * Real.exp (Frozen.energy Λ (Frozen.bond β a)
        (Frozen.site s a) (Frozen.merge (fun _ => true) b))) /
          Frozen.partition Λ (Frozen.bond β a) (Frozen.site s a) fun _ => true :=
    Frozen.sample_eq _ _ _ _ _
  change plusBox β s a Λ _ / plusBox β s a Λ _ = _
  rw [h1, h1, div_div_div_cancel_right₀ (Frozen.partition_pos _ _ _ _).ne', plusBox, Frozen.plus,
    Frozen.sample_eq, Frozen.partition]
  simp only [energy_update hx, Real.exp_add]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun b _ => by
    simp only [Pi.mul_apply]
    ring) (Finset.sum_congr rfl fun b _ => mul_comm _ _)

/-- The derivative of an expectation in one amplitude is a covariance. -/
theorem hasDerivAt_law (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (hx : 0 < a x)
    (hF : Continuous F) :
    HasDerivAt (fun t => ∫ ω, F ω ∂(Frozen.law β s (update a x t)).toMeasure)
      ((∫ ω, F ω * torque β s a x ω ∂(Frozen.law β s a).toMeasure) -
        (∫ ω, F ω ∂(Frozen.law β s a).toMeasure) *
          ∫ ω, torque β s a x ω ∂(Frozen.law β s a).toMeasure) (a x) := by
  let μ := (Frozen.law β s a).toMeasure
  have hc := continuous_torque β s a x
  have h (G : (Site → Bool) → ℝ) (hG : Continuous G) : HasDerivAt
      (fun t => ∫ ω, G ω * Real.exp ((t - a x) * torque β s a x ω) ∂μ)
        (∫ ω, G ω * torque β s a x ω ∂μ) (a x) := by
    have h1 := PhaseDiagram.Infrared.hasDerivAt_integral_compact (μ := μ)
      (fun t ω => G ω * Real.exp ((t - a x) * torque β s a x ω))
      (fun t ω => G ω * (Real.exp ((t - a x) * torque β s a x ω) * torque β s a x ω))
      (fun t => hG.mul (continuous_const.mul hc).rexp)
      ((hG.comp continuous_snd).mul ((((continuous_fst.sub continuous_const).mul
        (hc.comp continuous_snd)).rexp).mul (hc.comp continuous_snd)))
      (fun t ω => by
        have h2 := (((hasDerivAt_id' t).sub_const (a x)).mul_const (torque β s a x ω)).exp
        rw [one_mul] at h2
        exact h2.const_mul (G ω)) (a x)
    simpa only [sub_self, zero_mul, Real.exp_zero, one_mul] using h1
  have h2 := h (fun _ => 1) continuous_const
  simp only [one_mul] at h2
  have h3 := (h F hF).div h2 (by simp)
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul,
    one_pow, div_one] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  exact integral_update hβ ha s x ht.le hF

/-- Expectations are continuous in one amplitude. -/
theorem continuousOn_law (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (x : Site)
    (hF : Continuous F) : ContinuousOn
      (fun t => ∫ ω, F ω ∂(Frozen.law β s (update a x t)).toMeasure) (Set.Ici 0) := by
  have hc := continuous_torque β s a x
  have h (G : (Site → Bool) → ℝ) (hG : Continuous G) : Continuous
      fun t : ℝ => ∫ ω, G ω * Real.exp ((t - a x) * torque β s a x ω) ∂(Frozen.law β s a).toMeasure := by
    have := continuous_parametric_integral_of_continuous (μ := (Frozen.law β s a).toMeasure)
      (s := Set.univ) (f := fun t ω => G ω * Real.exp ((t - a x) * torque β s a x ω))
      ((hG.comp continuous_snd).mul (((continuous_fst.sub continuous_const).mul
        (hc.comp continuous_snd)).rexp)) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have h1 := h (fun _ => 1) continuous_const
  simp only [one_mul] at h1
  refine ((h F hF).div h1 fun t => (integral_exp_pos (integrable_law β s a
    (continuous_const.mul hc).rexp)).ne').continuousOn.congr fun t ht => ?_
  exact integral_update hβ ha s x ht hF

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
