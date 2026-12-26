module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Room

/-! Integration on tables with separated coordinate projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

variable {D g n R L : ℕ} {κ : ℝ} {m : Fin N}
  {z : Fin n → Fat.Cell} {σ : Equiv.Perm (Fin n)}

/-- Product of the cell bumps, before including the lattice volume element. -/
def bumps (R g : ℕ) (z : Fin n → Fat.Cell) (x : Fin n → Site) : ℝ :=
  ∏ v, Fat.bump g (z v) (Tensor.point R (x v))

theorem bumps_nonneg (R g : ℕ) (z : Fin n → Fat.Cell) (x : Fin n → Site) : 0 ≤ bumps R g z x :=
  prod_nonneg fun _ _ => Fat.bump_nonneg _ _ _

theorem bumps_le_one (R g : ℕ) (z : Fin n → Fat.Cell) (x : Fin n → Site) : bumps R g z x ≤ 1 :=
  prod_le_one₀ (fun _ _ => Fat.bump_nonneg _ _ _) fun _ _ => Fat.bump_le_one _ _ _

/-- Tables kept after the thin slices have been removed. -/
def kept (κ : ℝ) (L R n : ℕ) : Finset (Fin n → Site) :=
  (tables L R (Fin n)).filter fun x => ¬ Crowded κ R x

theorem kept_loose {x : Fin n → Site} (hx : x ∈ kept κ L R n) : Loose κ L R x := by
  obtain ⟨hx, ht⟩ := mem_filter.mp hx
  refine ⟨fun k => ?_, fun k l hkl a => ?_⟩
  · simpa only [Nat.cast_mul] using mem_box_norm.mp (Fintype.mem_piFinset.mp hx k)
  · exact le_of_not_ge fun ha => ht ⟨k, l, hkl, a, ha⟩

theorem kept_apart (hκ : 0 < κ) {p : Fin n → Space} (hp : corners R p ∈ kept κ L R n) :
    Circle.Apart p := by
  intro k l hkl a he
  refine (mem_filter.mp hp).2 ⟨k, l, hkl, a, ?_⟩
  simp only [corners, Tensor.corner, he, sub_self, abs_zero]
  positivity

/-- The step function supported on kept tables. -/
def selected (h : Threshold.BoundaryState β ν) (i j : Fin N) (κ : ℝ) (L g : ℕ)
    (z : Fin n → Fat.Cell) (σ : Equiv.Perm (Fin n)) (R : ℕ) (p : Fin n → Space) : ℝ :=
  if corners R p ∈ kept κ L R n then
    bumps R g z (corners R p) * density h i j R (corners R p) σ else 0

theorem measurable_selected (h : Threshold.BoundaryState β ν) (i j : Fin N) (κ : ℝ)
    (L g : ℕ) (z : Fin n → Fat.Cell) (σ : Equiv.Perm (Fin n)) (R : ℕ) :
    Measurable (selected h i j κ L g z σ R) :=
  (measurable_of_countable (fun x => if x ∈ kept κ L R n then
    bumps R g z x * density h i j R x σ else 0)).comp (measurable_corners R n)

theorem selected_dom (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hb : Chain.Bounded i j ν) (hL : Low i j ν) (hκ : 0 < κ) (hκ' : κ ≤ 1) (L g : ℕ)
    (z : Fin n → Fat.Cell) (hσ : ∀ v, σ v ≠ v) :
    ∃ B : (Fin n → Space) → ℝ, Integrable B volume ∧ ∀ᶠ R in atTop, ∀ p,
      0 ≤ selected h i j κ L g z σ R p ∧ selected h i j κ L g z σ R p ≤ B p := by
  obtain ⟨C, hc, hC⟩ := loose_density h hij hm hjm hb hL hκ hκ' L σ hσ
  let K := Metric.closedBall (0 : Fin n → Space) (2 * L + 2)
  refine ⟨K.indicator (fun _ => C), (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne), ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with R hR hR1 p
  unfold selected
  split_ifs with hp
  · rw [Set.indicator_of_mem (corners_bounded hR1 (mem_filter.mp hp).1)]
    exact ⟨mul_nonneg (bumps_nonneg _ _ _ _) (density_nonneg h hij _ _ _),
      (mul_le_of_le_one_left (density_nonneg h hij _ _ _) (bumps_le_one _ _ _ _)).trans
        (hR _ (kept_loose hp))⟩
  · exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => hc) _⟩

theorem selected_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {H : ℕ → ℝ}
    (hH : PointBound h i j (6 * D + 1) H) (hz : Fat.Apart z) (hD : ∀ v, z v ∈ Fat.cube D g)
    (hσ : ∀ v, σ v ≠ v) (hκ : 0 < κ) (L : ℕ) (p : Fin n → Space) :
    ∀ᶠ R in atTop, selected h i j κ L g z σ R p ≤
      (rooms g z).indicator (fun _ => cellCap H g z σ) p := by
  by_cases hp : p ∈ rooms g z
  · rw [Set.indicator_of_mem hp]
    have hc := cellCap_nonneg (hH n).1 g z σ
    by_cases ha : Circle.Apart p
    · filter_upwards [inside_rooms h hH hz hD hσ hp ha] with R hR
      unfold selected
      split_ifs
      · exact (mul_le_of_le_one_left (density_nonneg h hij _ _ _) (bumps_le_one _ _ _ _)).trans hR
      · exact hc
    · exact .of_forall fun R => by
        rw [selected, ite_eq_right (fun h' => ha (kept_apart hκ h'))]; exact hc
  · rw [Set.indicator_of_notMem hp]
    rw [mem_rooms] at hp
    push Not at hp
    obtain ⟨v, hv⟩ := hp
    filter_upwards [bump_vanish hv] with R hR
    have hb : bumps R g z (corners R p) = 0 :=
      prod_eq_zero (mem_univ v) hR
    simp [selected, hb]

theorem kept_sum (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hb : Chain.Bounded i j ν) (hL : Low i j ν) {H : ℕ → ℝ}
    (hH : PointBound h i j (6 * D + 1) H) (hz : Fat.Apart z) (hD : ∀ v, z v ∈ Fat.cube D g)
    (hσ : ∀ v, σ v ≠ v) (hκ : 0 < κ) (hκ' : κ ≤ 1) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∑ x ∈ kept κ L R n, (1 / (R : ℝ) ^ 3) ^ n *
        (bumps R g z x * density h i j R x σ) ≤
      H n * 2 ^ n * (∏ v, Fat.side g ^ 3 * Fat.near g (z v) (z (σ v))) + ε := by
  obtain ⟨B, hi, hB⟩ := selected_dom h hij hm hjm hb hL hκ hκ' L g z hσ
  have ht := integral_eventually_le hi (integrable_rooms g z (cellCap H g z σ))
    (fun _ => Set.indicator_nonneg (fun _ _ => cellCap_nonneg (hH n).1 _ _ _) _)
    (measurable_selected h i j κ L g z σ) hB (selected_le h hij hH hz hD hσ hκ L) hε
  filter_upwards [ht, eventually_gt_atTop 0] with R hR hR'
  rw [integral_rooms] at hR
  rw [← integral_corners hR' (kept κ L R n) (fun x => bumps R g z x * density h i j R x σ)]
  exact hR

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
