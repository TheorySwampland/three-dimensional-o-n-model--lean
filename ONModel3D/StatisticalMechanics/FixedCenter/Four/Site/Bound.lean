module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Reading
import Mathlib.Tactic

/-! One visit on the projected table law. The unread condition only
concerns histories where the visit is actually made. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Sweep (Table first second linear outer lift Knows Tame Smooth Data pendantData
  tame_indicator integral_mag integral_two tame_two integral_pendantData mean_add_calm
  calm_outer Calm calm_continuous)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b)
  (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (hca : c ≠ a) (hcb : c ≠ b) {R : (Vertex T → Spin N) → Finset (Vertex T)}

local notation "D" => pendantData β p s h hab
local notation "Z" => Table (Vertex T) (Residual a b)
local notation "X" => (fun z : Z => first β p s h x hab (R (lift hab z)) (lift hab z))
local notation "Δ" => (fun z : Z => second c β p s h x hab (R (lift hab z)) (lift hab z))
local notation "Q" => (fun z : Z => harmonic β p s h x hab (R (lift hab z)) (lift hab z))
local notation "κ" => ((Sum.inr x : Vertex T), (Subtype.mk c (And.intro hca hcb) : Residual a b))

include hβ hs hs1 hh hh1 in
theorem visit_bound (hR : Adapted a b R) (hl : Record.Levels R)
    {A : Set Z} {w w' w'' : Z → ℝ} (hA : MeasurableSet A)
    (hk : Knows (fun z => R (lift hab z)) (fun z => z ∈ A))
    (hx : ∀ z ∈ A, .inr x ∉ R (lift hab z))
    (h1 : Smooth κ w w') (h2 : Smooth κ w' w'')
    (hw : ∀ z ∈ A, ∀ z', (∀ v ∈ R (lift hab z), ∀ k, z (v,k) = z' (v,k)) →
      z κ = z' κ → w z = w z' ∧ w' z = w' z')
    {η : ℝ} (hη : 0 < η) :
    |∫ z, A.indicator (fun z => Data.mag D (.inr x) z * (z κ - Δ z / X z) * w z) z ∂Data.law D| ≤
      ∫ z, A.indicator (fun z => constant / η * (X z ^ 2 / Q z) +
        η * (Data.two D (.inr x) (.inr x) z * w' z ^ 2)) z ∂Data.law D := by
  let H := pendantAction (N := N) β p a b s h
  have hH : Continuous H := Moderate.Site.continuous_pendant β p s h
  have hr := read_outer hab hR
  have mx := measurable_first hab β p s h x hl
  have md := measurable_second hab β p s h x c hl
  have mq := measurable_harmonic hab β p s h x hl
  have hv (σ : Vertex T → Spin N) (he : outer a b σ ∈ A) : .inr x ∉ R σ := by
    rw [← hr σ]
    exact hx _ he
  have h3 := mean_visit p x hab hβ hs hs1 hh hh1 hca hcb hv hR hl hA
    (fun σ τ hst => iff_of_eq (knows_outer hab hR hk σ τ hst)) h1 h2
    (fun σ hσ z' hz hy => hw _ hσ z' (by rwa [hr]) hy) hη
  have hX (σ : Vertex T → Spin N) : X (outer a b σ) = first β p s h x hab (R σ) σ :=
    lift_look hab hR H _ σ
  have hΔ (σ : Vertex T → Spin N) : Δ (outer a b σ) = second c β p s h x hab (R σ) σ :=
    lift_look hab hR H _ σ
  have hQ (σ : Vertex T → Spin N) : Q (outer a b σ) = harmonic β p s h x hab (R σ) σ :=
    lift_look hab hR H _ σ
  dsimp only at hX hΔ hQ
  obtain ⟨K, hK⟩ := h1.tame.bounded
  obtain ⟨K', hK'⟩ := h1.tame'.bounded
  let g : Z → ℝ := A.indicator fun z => (z κ - Δ z / X z) * w z
  let g1 : Z → ℝ := A.indicator fun z => constant / η * (X z ^ 2 / Q z)
  let g2 : Z → ℝ := A.indicator fun z => η * w' z ^ 2
  have t0 : Tame g := by
    refine tame_indicator hA (((measurable_pi_apply _).sub (md.div mx)).mul h1.tame.measurable)
      (K := 2 * |K|) (by positivity) fun z hz hc => ?_
    rw [abs_mul]
    have hd := abs_ratio p x hab hβ hs hs1 hh hh1 hca (lift hab z) (hx z hz)
    exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hc _) hd).trans_eq (by norm_num)))
      ((hK z hc).trans (le_abs_self K)) (abs_nonneg _) zero_le_two
  have t1 : Tame g1 := by
    have hc := (div_pos constant_pos hη).le
    refine tame_indicator hA (measurable_const.mul ((mx.pow_const 2).div mq))
      (K := constant / η * ceiling N h) (mul_nonneg hc (ceiling_nonneg _ _)) fun z hz _ => ?_
    have hb := price_bounds p x hab hβ hs hs1 hh hh1 (lift hab z) (hx z hz)
    rw [abs_of_nonneg (mul_nonneg hc hb.1)]
    exact mul_le_mul_of_nonneg_left hb.2 hc
  have t2 : Tame g2 := by
    refine tame_indicator hA (measurable_const.mul (h1.tame'.measurable.pow_const 2))
      (K := η * |K'| ^ 2) (by positivity) fun z _ hc => ?_
    rw [abs_mul, abs_of_pos hη, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((hK' z hc).trans (le_abs_self K')) 2) hη.le
  have e1 : ∫ z, A.indicator (fun z => Data.mag D (.inr x) z *
      (z κ - Δ z / X z) * w z) z ∂Data.law D =
        mean H ((outer a b ⁻¹' A).indicator
          (linear β p s h x hab ⟨hca,hcb⟩ R w)) := by
    have e2 : ∀ z, A.indicator (fun z => Data.mag D (.inr x) z *
        (z κ - Δ z / X z) * w z) z =
          g z * Data.mag D (.inr x) z := fun z => by
      by_cases hz : z ∈ A
      · simp only [g, Set.indicator_of_mem hz]
        ring
      · simp only [g, Set.indicator_of_notMem hz, zero_mul]
    simp only [e2]
    rw [integral_mag hab β p s h t0]
    refine congrArg (mean _) (funext fun σ => ?_)
    by_cases hz : outer a b σ ∈ A
    · rw [Set.indicator_of_mem (show σ ∈ outer a b ⁻¹' A from hz)]
      simp only [g, Set.indicator_of_mem hz, linear]
      rw [hX, hΔ]
      ring
    · rw [Set.indicator_of_notMem (show σ ∉ outer a b ⁻¹' A from hz)]
      simp only [g, Set.indicator_of_notMem hz, zero_mul]
  have e3 : ∫ z, A.indicator (fun z => constant / η * (X z ^ 2 / Q z) +
      η * (Data.two D (.inr x) (.inr x) z * w' z ^ 2)) z ∂Data.law D =
        mean H ((outer a b ⁻¹' A).indicator (price β p s h x hab R η w')) := by
    have tt : Tame fun z => g2 z * Data.two D (.inr x) (.inr x) z :=
      t2.mul (tame_two hab p hβ hh.le _)
    have e4 : ∀ z, A.indicator (fun z => constant / η * (X z ^ 2 / Q z) +
        η * (Data.two D (.inr x) (.inr x) z * w' z ^ 2)) z =
          g1 z + g2 z * Data.two D (.inr x) (.inr x) z := fun z => by
      by_cases hz : z ∈ A
      · simp only [g1, g2, Set.indicator_of_mem hz]
        ring
      · simp only [g1, g2, Set.indicator_of_notMem hz, zero_mul, add_zero]
    have hsq : Calm fun σ : Vertex T → Spin N =>
        (σ (.inr x)).val a * (σ (.inr x)).val a -
          (σ (.inr x)).val b * (σ (.inr x)).val b :=
      calm_continuous (((Sweep.continuous_axis _ a).mul (Sweep.continuous_axis _ a)).sub
        ((Sweep.continuous_axis _ b).mul (Sweep.continuous_axis _ b)))
    simp only [e4]
    rw [integral_pendantData hab β p s h (f := fun z => g1 z + g2 z *
        Data.two D (.inr x) (.inr x) z) (t1.measurable.add tt.measurable),
      mean_add_calm hH (calm_outer t1) (calm_outer tt), ← integral_pendantData hab β p s h
        (f := fun z => g2 z * Data.two D (.inr x) (.inr x) z) tt.measurable,
      integral_two hab β p s h t2, ← mean_add_calm hH (calm_outer t1) ((calm_outer t2).mul hsq)]
    refine congrArg (mean _) (funext fun σ => ?_)
    by_cases hz : outer a b σ ∈ A
    · rw [Set.indicator_of_mem (show σ ∈ outer a b ⁻¹' A from hz)]
      simp only [g1, g2, Set.indicator_of_mem hz, price]
      rw [hX, hQ]
      ring
    · rw [Set.indicator_of_notMem (show σ ∉ outer a b ⁻¹' A from hz)]
      simp only [g1, g2, Set.indicator_of_notMem hz, zero_mul, add_zero]
  rw [e1, e3]
  exact h3

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
