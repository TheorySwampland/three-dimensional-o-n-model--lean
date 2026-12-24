module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Visit
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expected number of visits of the paths which start at one site, and are
stopped when they leave a set over finitely many sites. The bound is a sum over
these sites and has no clock, continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set ProbabilityTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal

variable {N : ℕ+} {β α : ℝ} {E : Axes N} {x y : Site} {B : Finset Site} {A : Set (State N)}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {F : State N → ℝ≥0∞}

/-- The measure on states with density r and the clock on finitely many sites. -/
def spread (α : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site)
    (r : Site → SpinConfiguration N → ℝ) : Measure (State N) :=
  ∑ x ∈ B, ((shade E ν).toMeasure.withDensity fun η =>
    ENNReal.ofReal (clock α E B η) * ENNReal.ofReal (r x η)).map (Prod.mk x)

theorem lintegral_spread (α : ℝ) (E : Axes N) (B : Finset Site)
    {r : Site → SpinConfiguration N → ℝ} (hr : ∀ x, Measurable (r x)) (hF : Measurable F) :
    ∫⁻ z, F z ∂spread α E ν B r = ∑ x ∈ B, ∫⁻ η, ENNReal.ofReal (clock α E B η) *
      (ENNReal.ofReal (r x η) * F (x, η)) ∂(shade E ν).toMeasure := by
  rw [spread, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : Measurable fun η =>
      ENNReal.ofReal (clock α E B η) * ENNReal.ofReal (r x η) :=
    (measurable_clock α E B).ennreal_ofReal.mul (hr x).ennreal_ofReal
  rw [lintegral_map hF measurable_prodMk_left]
  refine (lintegral_withDensity_eq_lintegral_mul _ hd (measurable_section hF x)).trans ?_
  exact lintegral_congr fun η => mul_assoc _ _ _

theorem mass_eq (hβ : 0 ≤ β) (α : ℝ) (E : Axes N) (B : Finset Site) (hF : Measurable F) :
    mass β α E ν B F = ∫⁻ z, F z ∂spread α E ν B (speed β E) :=
  (lintegral_spread α E B (measurable_speed hβ E) hF).symm

theorem entry_eq (hβ : 0 ≤ β) (α : ℝ) (E : Axes N) (B : Finset Site) (hF : Measurable F) :
    entry β α E ν B F = ∫⁻ z, F z ∂spread α E ν B (inflow β E) :=
  (lintegral_spread α E B (measurable_inflow hβ E) hF).symm

/-- The rate of the clock on finitely many sites. -/
def tick (B : Finset Site) : ℝ := (B.card : ℝ)⁻¹

theorem tick_nonneg (B : Finset Site) : 0 ≤ tick B := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem clock_le_one (hα : 0 ≤ α) (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) :
    clock α E B η ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα (allowance_nonneg E B η)))

/-- The clock is bounded below when its rate is the inverse number of the sites. -/
theorem one_le_clock (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) :
    1 ≤ Real.exp (Real.pi / 2) * clock (tick B) E B η := by
  rw [clock, ← Real.exp_add]
  refine Real.one_le_exp_iff.mpr ?_
  have h := mul_le_mul_of_nonneg_left (allowance_le E B η) (tick_nonneg B)
  have h1 : tick B * (B.card * (Real.pi / 2)) ≤ Real.pi / 2 := by
    rw [tick, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (inv_mul_le_one)
  linarith

/-- The constant in the bounds without the clock. -/
def toll (B : Finset Site) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (Real.pi / 2)) * B.card

theorem toll_ne_top (B : Finset Site) : toll B ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)

theorem lintegral_start_le (β : ℝ) (E : Axes N) (hx : x ∈ B) (F : State N → ℝ≥0∞) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * F (x, η) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (Real.exp (Real.pi / 2)) * mass β (tick B) E ν B F := by
  refine le_trans ?_ (mul_le_mul_right (Finset.single_le_sum
    (f := fun x => ∫⁻ η, ENNReal.ofReal (clock (tick B) E B η) * (ENNReal.ofReal (speed β E x η) *
      F (x, η)) ∂(shade E ν).toMeasure) (fun _ _ => zero_le) hx) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  dsimp only
  rw [← mul_assoc (ENNReal.ofReal (Real.exp _)), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (one_le_clock E B η))

/-- The expected sum along the paths which start at x. -/
theorem Walks.sum_le (h : Walks β E ν) (hA : MeasurableSet A) (hAB : ∀ z ∈ A, z.1 ∈ B)
    (hx : x ∈ B) (hF : Measurable F) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * act (green ((step h.nonneg E).restrict hA)) F (x, η)
        ∂(shade E ν).toMeasure ≤
      toll B * (ENNReal.ofReal (tick B) * mass β (tick B) E ν B F +
        entry β (tick B) E ν B F) := by
  have hc : (B.card : ℝ≥0∞) * ENNReal.ofReal (tick B) = 1 := by
    have h0 : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h0.le, tick, mul_inv_cancel₀ h0.ne',
      ENNReal.ofReal_one]
  have hg := measurable_act (green ((step h.nonneg E).restrict hA)) hF
  refine (lintegral_start_le β E hx _).trans ?_
  rw [toll, mul_assoc]
  gcongr
  have h1 := green_dual (Q := (step h.nonneg E).restrict hA) (c := ENNReal.ofReal (tick B))
    (m := spread (tick B) E ν B (speed β E)) (e := spread (tick B) E ν B (inflow β E))
    (fun G hG => by
      have h2 := h.step_le (α := tick B) (tick_nonneg B) hA hAB hG
      rwa [mass_eq h.nonneg _ _ _ (measurable_act _ hG), entry_eq h.nonneg _ _ _ (measurable_act _ hG),
        entry_eq h.nonneg _ _ _ hG] at h2) hF
  rw [← mass_eq h.nonneg _ _ _ hF, ← mass_eq h.nonneg _ _ _ hg, ← entry_eq h.nonneg _ _ _ hF] at h1
  have h3 := mul_le_mul_right h1 (B.card : ℝ≥0∞)
  rwa [← mul_assoc, hc, one_mul] at h3

/-- The times spent at the sites. -/
theorem Walks.hold_le (h : Walks β E ν) (hA : MeasurableSet A) (hAB : ∀ z ∈ A, z.1 ∈ B)
    (hx : x ∈ B) (hF : Measurable F) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * act (green ((step h.nonneg E).restrict hA))
        (act (Walk.hold β E) F) (x, η) ∂(shade E ν).toMeasure ≤
      toll B * ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (magnet β 0 (amplitude E.q η) y) * F (y, η)
        ∂(shade E ν).toMeasure := by
  refine (h.sum_le hA hAB hx (measurable_act _ hF)).trans ?_
  gcongr
  rw [mass, entry, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [h.hold (tick_nonneg B) hy hF]
  exact lintegral_mono fun η => mul_le_of_le_one_left zero_le
    (ENNReal.ofReal_le_one.mpr (clock_le_one (tick_nonneg B) E B η))

/-- The arrivals at the sites. -/
theorem Walks.arrive_le (h : Walks β E ν) (hA : MeasurableSet A) (hAB : ∀ z ∈ A, z.1 ∈ B)
    (hx : x ∈ B) {D : Set (State N)} (hD : MeasurableSet D) (hDB : ∀ z ∈ D, z.1 ∈ B)
    (hF : Measurable F) :
    ∫⁻ η, ENNReal.ofReal (speed β E x η) * act (green ((step h.nonneg E).restrict hA))
        (act (step h.nonneg E) (D.indicator F)) (x, η) ∂(shade E ν).toMeasure ≤
      toll B * ∑ y ∈ B, ∫⁻ η, ENNReal.ofReal (inflow β E y η) * D.indicator F (y, η)
        ∂(shade E ν).toMeasure := by
  have hDF := hF.indicator hD
  refine (h.sum_le hA hAB hx (measurable_act _ hDF)).trans ?_
  gcongr
  have h1 := h.step_le (α := tick B) (tick_nonneg B) hD hDB hDF
  have he : act ((step h.nonneg E).restrict hD) (D.indicator F) =
      act (step h.nonneg E) (D.indicator F) := funext fun z => by
    rw [act_restrict, indicator_indicator, inter_self]
  rw [he] at h1
  refine h1.trans (Finset.sum_le_sum fun y _ => lintegral_mono fun η => ?_)
  exact mul_le_of_le_one_left zero_le
    (ENNReal.ofReal_le_one.mpr (clock_le_one (tick_nonneg B) E B η))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
