module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Value
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Trail
import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The joint law of the environments at the start and at the first arrival at a site
outside a set. Both marginals are dominated by the law of the environment, so
the block estimate for two environments makes a long passage before the retained
set rare, continuity/scalar-variance/potential.md (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open Retain (kept obstacle block)
open scoped ENNReal Classical

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N} {B : Finset Site}
  {A D : Set (State N)} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The expected value at the first arrival in D of the paths which move in A. -/
def exit (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (D : Set (State N))
    (F : State N → ℝ≥0∞) : State N → ℝ≥0∞ :=
  act (green ((step hβ E).restrict hA)) (act (step hβ E) (D.indicator F))

theorem exit_eq (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D)
    {F : State N → ℝ≥0∞} (hF : Measurable F) (z : State N) : exit hβ E hA D F z =
      act ((step hβ E).restrict hD ∘ₖ green ((step hβ E).restrict hA)) F z := by
  rw [act_comp _ _ hF, exit]
  exact lintegral_congr fun w => (act_restrict _ hD F w).symm

/-- The probability of an arrival is at most one. -/
theorem exit_one_le (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAD : Disjoint A D) (z : State N) : exit hβ E hA D (fun _ => 1) z ≤ 1 := by
  have h1 : Measurable (D.indicator fun _ : State N => (1:ℝ≥0∞)) := measurable_const.indicator hD
  have h2 : Measurable (A.indicator fun _ : State N => (1:ℝ≥0∞)) := measurable_const.indicator hA
  refine green_le_of_super (G := fun _ => 1) (measurable_act _ h1) measurable_const univ
    (fun w _ => ?_) (fun w _ H K _ _ h => act_mono _ (fun v => h v (mem_univ v)) w) (mem_univ z)
  rw [act_restrict, ← act_add _ h1]
  refine (act_mono _ (fun v => ?_) w).trans (act_step_one_le hβ E w)
  by_cases h3 : v ∈ D
  · rw [indicator_of_mem h3, indicator_of_notMem fun h4 => disjoint_left.mp hAD h4 h3, add_zero]
  · rw [indicator_of_notMem h3, zero_add]
    exact indicator_le_self _ _ _

/-- The law of the environment at the arrival, for a given start. -/
def landing (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D) (x : Site) :
    Kernel (SpinConfiguration N) (SpinConfiguration N) :=
  (((step hβ E).restrict hD ∘ₖ green ((step hβ E).restrict hA)).comap (Prod.mk x)
    measurable_prodMk_left).map Prod.snd

theorem lintegral_landing (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (x : Site) (η : SpinConfiguration N) {F : SpinConfiguration N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F ζ ∂landing hβ E hA hD x η = exit hβ E hA D (fun w => F w.2) (x, η) := by
  have hF' : Measurable fun w : State N => F w.2 := hF.comp measurable_snd
  rw [landing, Kernel.lintegral_map _ measurable_snd _ hF, Kernel.lintegral_comap,
    exit_eq hβ E hA hD hF']
  rfl

theorem finite_landing (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAD : Disjoint A D) (x : Site) : IsFiniteKernel (landing hβ E hA hD x) :=
  ⟨1, ENNReal.one_lt_top, fun η => by
    rw [← lintegral_one, lintegral_landing hβ E hA hD x η measurable_const]
    exact exit_one_le hβ E hA hD hAD _⟩

/-- The weight of the starts in A. -/
def start (β : ℝ) (E : Axes N) (A : Set (State N)) (x : Site) (η : SpinConfiguration N) : ℝ≥0∞ :=
  ENNReal.ofReal (speed β E x η) * A.indicator (fun _ => 1) (x, η)

theorem start_le (β : ℝ) (E : Axes N) (A : Set (State N)) (x : Site)
    (η : SpinConfiguration N) : start β E A x η ≤ ENNReal.ofReal (speed β E x η) :=
  mul_le_of_le_one_right zero_le (indicator_le_self _ _ _)

theorem start_le_one (hβ : 0 ≤ β) (E : Axes N) (A : Set (State N)) (x : Site)
    (η : SpinConfiguration N) : start β E A x η ≤ 1 :=
  (start_le β E A x η).trans (ENNReal.ofReal_le_one.mpr (speed_le_one β E x η hβ))

theorem measurable_start (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (x : Site) :
    Measurable (start β E A x) :=
  (measurable_speed hβ E x).ennreal_ofReal.mul
    (measurable_section (measurable_const.indicator hA) x)

/-- The joint law of the first and the last environment. -/
def passage (hβ : 0 ≤ β) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hA : MeasurableSet A) (hD : MeasurableSet D) (x : Site) :
    Measure (SpinConfiguration N × SpinConfiguration N) :=
  ((shade E ν).toMeasure.withDensity (start β E A x)) ⊗ₘ landing hβ E hA hD x

theorem lintegral_passage (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAD : Disjoint A D) (x : Site) {F : SpinConfiguration N × SpinConfiguration N → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ w, F w ∂passage hβ E ν hA hD x =
      ∫⁻ η, start β E A x η * exit hβ E hA D (fun w => F (η, w.2)) (x, η)
        ∂(shade E ν).toMeasure := by
  have := finite_landing hβ E hA hD hAD x
  have hs := measurable_start hβ E hA x
  rw [passage, Measure.lintegral_compProd hF]
  refine (lintegral_withDensity_eq_lintegral_mul _ hs hF.lintegral_kernel_prod_right').trans ?_
  refine lintegral_congr fun η => ?_
  have hF' : Measurable fun ζ => F (η, ζ) := hF.comp measurable_prodMk_left
  rw [Pi.mul_apply, lintegral_landing hβ E hA hD x η hF']

theorem fst_passage_le (hβ : 0 ≤ β) (E : Axes N) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAD : Disjoint A D) (x : Site) {K : ℝ≥0∞} (hK : 1 ≤ K) :
    (passage hβ E ν hA hD x).map Prod.fst ≤ K • (shade E ν).toMeasure := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hi : Measurable (s.indicator fun _ : SpinConfiguration N => (1:ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hu (μ : Measure (SpinConfiguration N)) : μ s = ∫⁻ a, s.indicator (fun _ => 1) a ∂μ :=
    (lintegral_indicator_one hs).symm
  rw [smul_apply, hu, hu, lintegral_map hi measurable_fst]
  refine (lintegral_passage hβ E hA hD hAD x (hi.comp measurable_fst)).trans_le ?_
  refine le_trans ?_ (le_mul_of_one_le_left zero_le hK)
  refine lintegral_mono fun η => (mul_le_of_le_one_left zero_le (start_le_one hβ E A x η)).trans ?_
  by_cases h : η ∈ s
  · simp only [comp_apply, indicator_of_mem h]
    exact exit_one_le hβ E hA hD hAD _
  · simp only [comp_apply, indicator_of_notMem h]
    simp [exit, act]

/-- The factor in the marginal bound at the arrival. -/
def excess (β : ℝ) (B : Finset Site) : ℝ≥0∞ := 1 + toll B * ENNReal.ofReal (6 * β)

theorem excess_ne_top (β : ℝ) (B : Finset Site) : excess β B ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (toll_ne_top B) ENNReal.ofReal_ne_top⟩

/-- The values at the first arrival at y. -/
theorem Walks.exit_le (h : Walks β E ν) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAB : ∀ z ∈ A, z.1 ∈ B) (hDB : ∀ z ∈ D, z.1 ∈ B) (hx : x ∈ B) {F : State N → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ η, start β E A x η * exit h.nonneg E hA D F (x, η) ∂(shade E ν).toMeasure ≤
      excess β B * ∑ y ∈ B, ∫⁻ η, D.indicator F (y, η) ∂(shade E ν).toMeasure := by
  refine (lintegral_mono fun η => mul_le_mul_left (start_le β E A x η) _).trans ?_
  refine (h.arrive_le hA hAB hx hD hDB hF).trans ?_
  rw [excess]
  refine le_trans ?_ (mul_le_mul_left (le_add_self : toll B * ENNReal.ofReal (6 * β) ≤ _) _)
  rw [mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact inflow_le h.nonneg E y _

theorem Walks.snd_passage_le (h : Walks β E ν) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hAD : Disjoint A D) (hAB : ∀ z ∈ A, z.1 ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (hDy : ∀ z ∈ D, z.1 = y) :
    (passage h.nonneg E ν hA hD x).map Prod.snd ≤ excess β B • (shade E ν).toMeasure := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hi : Measurable (s.indicator fun _ : SpinConfiguration N => (1:ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hu (μ : Measure (SpinConfiguration N)) : μ s = ∫⁻ a, s.indicator (fun _ => 1) a ∂μ :=
    (lintegral_indicator_one hs).symm
  rw [smul_apply, hu, hu, lintegral_map hi measurable_snd]
  refine (lintegral_passage h.nonneg E hA hD hAD x (hi.comp measurable_snd)).trans_le ?_
  refine (h.exit_le hA hD hAB (fun z hz => hDy z hz ▸ hy) hx (hi.comp measurable_snd)).trans ?_
  rw [smul_eq_mul]
  gcongr
  refine (Finset.sum_eq_single_of_mem y hy fun z _ hz => ?_).trans_le ?_
  · refine (lintegral_congr fun η => indicator_of_notMem (fun h1 => hz (hDy _ h1)) _).trans ?_
    exact lintegral_zero
  · exact lintegral_mono fun η => indicator_le_self _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
