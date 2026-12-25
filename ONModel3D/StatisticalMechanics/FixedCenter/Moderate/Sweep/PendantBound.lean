module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantValid

/-! The visits of the pendants are valid with the constant `exp 64`, moderate.md,
section 四. The constant does not depend on the torus, the field, the anisotropy, the
probability of the coins and the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}
  (hab : a ≠ b) {β : ℝ} (p : Site →+ T) {s h : ℝ}

omit [AddCommGroup T] [DecidableEq T] in
theorem mean_add_calm {H F G : (Vertex T → Spin N) → ℝ} (hH : Continuous H) (hF : Calm F)
    (hG : Calm G) : mean H (fun σ => F σ + G σ) = mean H F + mean H G := by
  have := Record.law_probability hH
  rw [Record.mean_eq_integral, Record.mean_eq_integral, Record.mean_eq_integral]
  exact integral_add hF.integrable hG.integrable

omit [Fintype T] [DecidableEq T] [AddCommGroup T] in
theorem load_nonneg (hh : 0 ≤ h) (i : Vertex T) : 0 ≤ load h i := by
  rcases i with i | i
  · exact le_rfl
  · exact hh

theorem tame_two (hβ : 0 ≤ β) (hh : 0 ≤ h) (i : Vertex T) :
    Tame ((pendantData β p s h hab).two i i) :=
  ⟨((continuous_split i i).comp (continuous_lift hab)).measurable, 1, fun z _ =>
    abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (Large.Plane.split_nonneg
      (Site.strength_nonneg hβ) (load_nonneg hh) (lift hab z) i i), split_le_one _ i i⟩⟩

variable (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (e : Fin (Fintype.card T) ≃ T) {m : ℕ} (axes : Fin (m + 1) → Residual a b) {q l : ℝ}

local notation "V" => pendants β p s h hab e axes q l
local notation "D" => pendantData β p s h hab

include hβ hs hs1 hh hh1 in
/-- The one-site bound of a visit in Young form. -/
theorem visit_bound (hl : 0 < l) (i : Fin (Fintype.card T)) (ω : Fin (Fintype.card T) → Bool)
    {A : Set (Table (Vertex T) (Residual a b))} {w w' w'' : Table (Vertex T) (Residual a b) → ℝ}
    (hA : MeasurableSet A) (hk : Knows (Visit.read V i ω) (fun z => z ∈ A))
    (hx : ∀ z ∈ A, l ≤ Visit.x V i ω z) (h1 : Smooth (.inr (e i), axes 0) w w')
    (h2 : Smooth (.inr (e i), axes 0) w' w'')
    (hw : ∀ z ∈ A, ∀ z', (∀ v ∈ Visit.read V i ω z, ∀ k, z (v, k) = z' (v, k)) →
      Visit.height V i z = Visit.height V i z' → w z = w z' ∧ w' z = w' z')
    {η : ℝ} (hη : 0 < η) :
    |∫ z, A.indicator (fun z => Data.mag D (.inr (e i)) z *
        (Visit.height V i z - Visit.d V i ω z / Visit.x V i ω z) * w z) z ∂Data.law D| ≤
      ∫ z, A.indicator (fun z => Real.exp 64 / (η * Visit.x V i ω z ^ 2) +
        η * (Data.two D (.inr (e i)) (.inr (e i)) z * w' z ^ 2)) z ∂Data.law D := by
  let H := pendantAction (N := N) β p a b s h
  have hH : Continuous H := Site.continuous_pendant β p s h
  let R (σ : Vertex T → Spin N) := visited hab H e l (ω ∘ e.symm) σ i
  have hread (σ : Vertex T → Spin N) : Visit.read V i ω (outer a b σ) = R σ :=
    visited_lift hab H e l _ σ i
  have mx := measurable_first (β := β) (s := s) (h := h) (q := q) (l := l) hab p e axes ω i
  have md := measurable_second (β := β) (s := s) (h := h) (q := q) (l := l) hab p e axes ω i
  have hpos := first_pos (q := q) (l := l) hab p hβ hs hs1 hh hh1 e axes ω i
  have h3 := mean_visit p (e i) hab hβ hs hs1 hh hh1 (axes 0).property.1 (axes 0).property.2
    (R := R) (fun σ => notMem_visited hab H e l _ σ i i le_rfl)
    (Record.adapted_visited hab e l (ω ∘ e.symm) i)
    (Record.levels_visited hab e l (ω ∘ e.symm) hH i) hA
    (fun σ τ hst => iff_of_eq (knows_outer hab p e axes ω i hk σ τ hst)) h1 h2
    (fun σ hσ z' hz hy => hw _ hσ z' (by rwa [hread]) hy) hη hl
    (fun σ hσ => (hx _ hσ).trans_eq (first_outer hab p e axes ω i σ))
  obtain ⟨K, hK⟩ := h1.tame.bounded
  obtain ⟨K', hK'⟩ := h1.tame'.bounded
  let g : Table (Vertex T) (Residual a b) → ℝ := A.indicator fun z =>
    (Visit.height V i z - Visit.d V i ω z / Visit.x V i ω z) * w z
  let g1 : Table (Vertex T) (Residual a b) → ℝ := A.indicator fun z =>
    Real.exp 64 / (η * Visit.x V i ω z ^ 2)
  let g2 : Table (Vertex T) (Residual a b) → ℝ := A.indicator fun z => η * w' z ^ 2
  have t0 : Tame g := by
    refine tame_indicator hA (((measurable_pi_apply _).sub (md.div mx)).mul h1.tame.measurable)
      (K := (1 + 1 / l) * |K|) (by positivity) fun z hz hc => ?_
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add (hc _) ?_))
      ((hK z hc).trans (le_abs_self K)) (abs_nonneg _) (by positivity)
    rw [abs_div, abs_of_pos (hpos z)]
    exact div_le_div₀ zero_le_one (second_le_one hab p e axes ω i z) hl (hx z hz)
  have t1 : Tame g1 := by
    refine tame_indicator hA (measurable_const.div (measurable_const.mul (mx.pow_const 2)))
      (K := Real.exp 64 / (η * l ^ 2)) (by positivity) fun z hz _ => ?_
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (hx z hz) 2) hη.le)
  have t2 : Tame g2 := by
    refine tame_indicator hA (measurable_const.mul (h1.tame'.measurable.pow_const 2))
      (K := η * |K'| ^ 2) (by positivity) fun z _ hc => ?_
    rw [abs_mul, abs_of_pos hη, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((hK' z hc).trans (le_abs_self K')) 2) hη.le
  have e1 : ∫ z, A.indicator (fun z => Data.mag D (.inr (e i)) z *
      (Visit.height V i z - Visit.d V i ω z / Visit.x V i ω z) * w z) z ∂Data.law D =
        mean H ((outer a b ⁻¹' A).indicator
          (linear β p s h (e i) hab (axes 0).property R w)) := by
    have e2 : ∀ z, A.indicator (fun z => Data.mag D (.inr (e i)) z *
        (Visit.height V i z - Visit.d V i ω z / Visit.x V i ω z) * w z) z =
          g z * Data.mag D (.inr (e i)) z := fun z => by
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
      rw [first_outer, second_outer]
      change (outer a b σ (.inr (e i), axes 0) - _) * _ * _ = _
      ring
    · rw [Set.indicator_of_notMem (show σ ∉ outer a b ⁻¹' A from hz)]
      simp only [g, Set.indicator_of_notMem hz, zero_mul]
  have e3 : ∫ z, A.indicator (fun z => Real.exp 64 / (η * Visit.x V i ω z ^ 2) +
      η * (Data.two D (.inr (e i)) (.inr (e i)) z * w' z ^ 2)) z ∂Data.law D =
        mean H ((outer a b ⁻¹' A).indicator (price β p s h (e i) hab R η w')) := by
    have tt : Tame fun z => g2 z * Data.two D (.inr (e i)) (.inr (e i)) z :=
      t2.mul (tame_two hab p hβ hh.le _)
    have e4 : ∀ z, A.indicator (fun z => Real.exp 64 / (η * Visit.x V i ω z ^ 2) +
        η * (Data.two D (.inr (e i)) (.inr (e i)) z * w' z ^ 2)) z =
          g1 z + g2 z * Data.two D (.inr (e i)) (.inr (e i)) z := fun z => by
      by_cases hz : z ∈ A
      · simp only [g1, g2, Set.indicator_of_mem hz]
        ring
      · simp only [g1, g2, Set.indicator_of_notMem hz, zero_mul, add_zero]
    have hsq : Calm fun σ : Vertex T → Spin N =>
        (σ (.inr (e i))).val a * (σ (.inr (e i))).val a -
          (σ (.inr (e i))).val b * (σ (.inr (e i))).val b :=
      calm_continuous (((continuous_axis _ a).mul (continuous_axis _ a)).sub
        ((continuous_axis _ b).mul (continuous_axis _ b)))
    simp only [e4]
    rw [integral_pendantData hab β p s h (f := fun z => g1 z + g2 z *
        Data.two D (.inr (e i)) (.inr (e i)) z) (t1.measurable.add tt.measurable),
      mean_add_calm hH (calm_outer t1) (calm_outer tt), ← integral_pendantData hab β p s h
        (f := fun z => g2 z * Data.two D (.inr (e i)) (.inr (e i)) z) tt.measurable,
      integral_two hab β p s h t2, ← mean_add_calm hH (calm_outer t1) ((calm_outer t2).mul hsq)]
    refine congrArg (mean _) (funext fun σ => ?_)
    by_cases hz : outer a b σ ∈ A
    · rw [Set.indicator_of_mem (show σ ∈ outer a b ⁻¹' A from hz)]
      simp only [g1, g2, Set.indicator_of_mem hz, price]
      rw [first_outer]
      ring
    · rw [Set.indicator_of_notMem (show σ ∉ outer a b ⁻¹' A from hz)]
      simp only [g1, g2, Set.indicator_of_notMem hz, zero_mul, add_zero]
  rw [e1, e3]
  exact h3

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
