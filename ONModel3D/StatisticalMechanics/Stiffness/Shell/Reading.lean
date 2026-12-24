module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Fiber
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Post
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Instance
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Agent
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The retained set of the environment read at a configuration: its representatives
are near, both heights are bounded below there, and the potential at the
representatives has a weighted gradient with total mean square of the order of
the scale, continuity/scalar-variance/shell.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (Source bulk Moments Energy Moderate Nearby conductance)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The representative of a site in the retained set of the environment. -/
def seat (β : ℝ) (E : Axes N) (t : ℝ) (σ : SpinConfiguration N) (x : Site) : Site :=
  Retain.agent (Retain.obstacle β E t σ σ) x

/-- The weight of a bond for the representatives in the retained set. -/
def fare (β : ℝ) (E : Axes N) (t : ℝ) (e : LatticeBond) (σ : SpinConfiguration N) : ℝ :=
  Retain.weight (Retain.obstacle β E t σ σ) e

theorem obstacle_cover (β : ℝ) (E : Axes N) (t : ℝ) (σ : SpinConfiguration N) :
    Retain.obstacle β E t (cover E σ) (cover E σ) = Retain.obstacle β E t σ σ := by
  rw [Retain.obstacle, Retain.obstacle, Retain.low, Retain.low, amplitude_p_cover,
    amplitude_q_cover]

/-- An expectation of a function of the environment. -/
theorem lintegral_shade {f : SpinConfiguration N → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ σ, f (cover E σ) = f σ) : ∫⁻ η, f η ∂(shade E ν).toMeasure = ∫⁻ σ, f σ ∂ν.toMeasure := by
  rw [Span.shade_eq, lintegral_map hf (continuous_cover E).measurable]
  exact lintegral_congr h

theorem ae_of_shade {P : SpinConfiguration N → Prop} (h : ∀ᵐ η ∂(shade E ν).toMeasure, P η)
    (hc : ∀ σ, P (cover E σ) → P σ) : ∀ᵐ σ ∂ν.toMeasure, P σ :=
  (Span.ae_cover h).mono hc

theorem seat_cover (σ : SpinConfiguration N) : seat β E t (cover E σ) = seat β E t σ := by
  funext x
  rw [seat, seat, obstacle_cover]

/-- The representatives are near. -/
theorem exists_nearby (h : Retain.HasRetainedSet β E ν t) :
    ∃ b B : ℝ, Nearby ν.toMeasure b B (seat β E t) := by
  obtain ⟨C, c, hc, hC⟩ := h.near
  have hm (x : Site) : Measurable fun σ : SpinConfiguration N => seat β E t σ x :=
    h.stationary.measurable_agent x
  refine ⟨c, C, fun x y => hm x (measurableSet_singleton y), hc, fun x l => ?_⟩
  have hA : MeasurableSet {σ : SpinConfiguration N | (l:ℝ) ≤ dist (seat β E t σ x) x} :=
    hm x (Set.to_countable {y : Site | (l:ℝ) ≤ dist y x}).measurableSet
  rw [← Retain.shade_real (E := E) hA fun σ => by rw [Set.mem_ofPred_eq, seat_cover]; rfl]
  refine (measureReal_mono fun σ hσ => ?_).trans (hC x l)
  exact ⟨x, .inl rfl, by rw [dist_comm]; exact hσ⟩

theorem ae_tame (h : Retain.HasRetainedSet β E ν t) :
    ∀ᵐ σ ∂ν.toMeasure, Geometry.Tame (Retain.obstacle β E t σ σ) := by
  obtain ⟨C, c, -, hC⟩ := h.small
  have hd : Measurable fun η : SpinConfiguration N => (η, η) := measurable_id.prodMk measurable_id
  have h1 := (hC ((shade E ν).toMeasure.map fun η => (η, η)) 1 le_rfl ENNReal.one_ne_top
    (by rw [Measure.map_map measurable_fst hd, one_smul]; exact (Measure.map_id).le)
    (by rw [Measure.map_map measurable_snd hd, one_smul]; exact (Measure.map_id).le)).1
  exact ae_of_shade (ae_of_ae_map hd.aemeasurable h1) fun σ hσ => by rwa [obstacle_cover] at hσ

/-- Both heights are bounded below at the representatives. -/
theorem ae_high (h : Retain.HasRetainedSet β E ν t) : ∀ᵐ σ ∂ν.toMeasure, ∀ x,
    t ≤ height β 0 (amplitude E.p σ) (seat β E t σ x) ∧
      t ≤ height β 0 (amplitude E.q σ) (seat β E t σ x) := by
  filter_upwards [ae_tame h] with σ hσ x
  exact h.high σ _ (Retain.agent_mem hσ x) _ ((dist_self (seat β E t σ x)).trans_le zero_le_two)

theorem one_le_fare (β : ℝ) (E : Axes N) (t : ℝ) (e : LatticeBond) (σ : SpinConfiguration N) :
    1 ≤ fare β E t e σ := by
  have h : (0:ℝ) ≤ Retain.reach (Retain.obstacle β E t σ σ) e.1 := Nat.cast_nonneg _
  have h1 : (1:ℝ) ≤ (2 * (Retain.reach (Retain.obstacle β E t σ σ) e.1 : ℝ) + 5) ^ 6 :=
    one_le_pow₀ (by linarith)
  rw [fare, Retain.weight]
  linarith

theorem fare_moment (h : Retain.HasRetainedSet β E ν t) (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ e,
    ∫⁻ σ, ENNReal.ofReal (fare β E t e σ) ^ k ∂ν.toMeasure ≤ C := by
  obtain ⟨C, hC⟩ := h.moment k
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun e => ?_⟩
  have hm : Measurable (fare β E t e) := h.stationary.measurable_weight e
  rw [← lintegral_shade (E := E) (hm.ennreal_ofReal.pow_const k) fun σ => by
    rw [fare, fare, obstacle_cover]]
  refine (lintegral_mono fun η => ?_).trans (hC e)
  exact (ENNReal.ofReal_pow (zero_le_one.trans (one_le_fare β E t e η)) k).ge

/-- All moments of the potentials of a class of sources. -/
theorem exists_moderate (hm : Moments β E ν) (L₀ : ℕ) : ∃ m : ℕ → ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g,
    Source L₀ R Q g → ∀ x, Moderate ν.toMeasure m (bulk β E R Q g x) := by
  choose m hm using hm L₀
  exact ⟨m, fun R hR Q g hg x => ⟨(hm 0 R hR Q g hg x).1, fun q => (hm q R hR Q g hg x).2.1,
    fun q => (hm q R hR Q g hg x).2.2⟩⟩

/-- The energy over all bonds of the lattice. -/
theorem exists_energy (hβ : 0 ≤ β) (hm : Moments β E ν) (he : Energy β E ν) (L₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g →
      ∫⁻ σ, ∑' e, rise (conductance β E) (fun x => bulk β E R Q g x σ) e σ ∂ν.toMeasure ≤ C * R := by
  obtain ⟨m, hm⟩ := exists_moderate hm L₀
  obtain ⟨C, hC⟩ := he L₀
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun R hR Q g hg => ?_⟩
  have hU := hm R hR Q g hg
  have hd (e : LatticeBond) := (hU (target e)).sub (hU e.1)
  have hr (e : LatticeBond) : Integrable (fun σ => conductance β E e σ *
      (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2) ν.toMeasure := by
    refine (hd e).memLp_two.integrable_sq.bdd_mul (c := 2 * β)
      (Compact.measurable_conductance hβ e).aestronglyMeasurable (.of_forall fun σ => ?_)
    rw [Real.norm_of_nonneg (Compact.conductance_mem hβ e σ).1]
    exact (Compact.conductance_mem hβ e σ).2
  have h0 (e : LatticeBond) (σ : SpinConfiguration N) : 0 ≤ conductance β E e σ *
      (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 :=
    mul_nonneg (Compact.conductance_mem hβ e σ).1 (sq_nonneg _)
  simp only [rise]
  rw [lintegral_tsum fun e => (hr e).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg R)]
  refine Summable.tsum_le_of_sum_le CompleteLattice.summable fun F => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hC R hR Q g hg F))
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ => integral_nonneg (h0 e)]
  exact Finset.sum_congr rfl fun e _ =>
    (ofReal_integral_eq_lintegral_ofReal (hr e) (.of_forall (h0 e))).symm

/-- The slope of the potential between the representatives of the ends of a bond. -/
def lean (β : ℝ) (E : Axes N) (t : ℝ) (u : Site → ℝ) (e : LatticeBond)
    (σ : SpinConfiguration N) : ℝ≥0∞ :=
  ENNReal.ofReal ((u (seat β E t σ (target e)) - u (seat β E t σ e.1)) ^ 2 / fare β E t e σ)

/-- shell.md (4). -/
theorem exists_lean (hβ : 0 ≤ β) (hm : Moments β E ν) (he : Energy β E ν)
    (h : Retain.HasRetainedSet β E ν t) (L₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g →
      ∫⁻ σ, ∑' e, lean β E t (fun x => bulk β E R Q g x σ) e σ ∂ν.toMeasure ≤ C * R := by
  obtain ⟨C, hC, h1⟩ := exists_energy hβ hm he L₀
  obtain ⟨K, hK⟩ := h.detour
  refine ⟨ENNReal.ofReal K * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun R hR Q g hg => ?_⟩
  have h2 := Span.ae_cover hK
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (h1 R hR Q g hg) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h2] with σ hσ
  have h3 := hσ fun x => bulk β E R Q g x σ
  simp only [obstacle_cover] at h3
  refine h3.trans (le_of_eq ?_)
  rw [Retain.energy]
  simp only [Retain.conductance, amplitude_p_cover, amplitude_q_cover]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
