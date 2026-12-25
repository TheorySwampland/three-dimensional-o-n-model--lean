module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Scale

/-! Integration against the windows of the cells away from the ends of the tubes.
The walls and the discarded cells both have vanishing volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {g g₀ D b k : ℕ} {F : Space → ℝ≥0∞} {M : ℝ≥0∞} {U : Finset Cell} {x : Cell}

/-- The integral on the region. -/
def region (g : ℕ) (U : Finset Cell) (F : Space → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ p ∈ U, ∫⁻ y in room g p, F y

/-- The integral with the windows of the cells. -/
def fit (g : ℕ) (U : Finset Cell) (F : Space → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x ∈ U, ∫⁻ y, ENNReal.ofReal (bump g x y) * F y

theorem region_const (g : ℕ) (U : Finset Cell) (M : ℝ≥0∞) :
    region g U (fun _ => M) = M * ENNReal.ofReal (size g U) := by
  simp only [region, setLIntegral_const, volume_room, sum_const, nsmul_eq_mul, size,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

theorem region_mono {F' : Space → ℝ≥0∞} (h : ∀ p ∈ U, ∀ y ∈ room g p, F y ≤ F' y) :
    region g U F ≤ region g U F' :=
  sum_le_sum fun p hp => setLIntegral_mono' (measurableSet_room _ _) (h p hp)

theorem region_ne_top (hM : M ≠ ∞) (h : ∀ p ∈ U, ∀ y ∈ room g p, F y ≤ M) :
    region g U F ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (region_mono (F' := fun _ => M) h)
  rw [region_const]
  exact ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top

theorem fit_mono {U' : Finset Cell} (h : U ⊆ U') : fit g U F ≤ fit g U' F :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => zero_le

theorem fit_le (hg : g₀ ≤ g) (hF : Measurable F) :
    fit g (refine_cells g₀ g U) F ≤ region g₀ U F := by
  rw [fit, sum_refine]
  exact sum_le_sum fun p _ => parts_le hg F hF p

theorem fit_bound (hF : Measurable F) (h : ∀ y, F y ≤ M) :
    fit g U F ≤ M * ENNReal.ofReal (size g U) := by
  rw [← region_const]
  exact (fit_mono (g := g) (F := F) (U' := refine_cells g g U) fun x hx =>
    mem_biUnion.mpr ⟨x, hx, self_mem_parts⟩).trans
      ((fit_le le_rfl hF).trans (region_mono fun _ _ y _ => h y))

theorem fit_ge (hg : g₀ ≤ g) (hF : Measurable F) (h : ∀ y, F y ≤ M) {P : Finset Cell}
    (hP : P ⊆ refine_cells g₀ g U) : region g₀ U F ≤ fit g P F +
      (M * ENNReal.ofReal (size g (refine_cells g₀ g U \ P)) +
        U.card * (M * ENNReal.ofReal (side g₀ ^ 3 * (12 / 2 ^ (g + 3))))) := by
  have h1 := sum_le_sum (s := U) fun p _ => parts_ge hg F hF h p
  rw [sum_add_distrib, ← sum_refine, sum_const, nsmul_eq_mul] at h1
  have h2 : fit g (refine_cells g₀ g U) F =
      fit g P F + fit g (refine_cells g₀ g U \ P) F := by
    unfold fit
    rw [add_comm, sum_sdiff hP]
  rw [← add_assoc]
  refine h1.trans (add_le_add_left ?_ _)
  exact h2.le.trans (add_le_add_right (fit_bound hF h) _)

theorem tendsto_fit (k g₀ : ℕ) (U : Finset Cell) (hF : Measurable F) (hM : M ≠ ∞)
    (h : ∀ y, F y ≤ M) : Tendsto (fun t : Run => fit t.g (t.cells k g₀ U) F) refineLimit
      (𝓝 (region g₀ U F)) := by
  have hX := region_ne_top (g := g₀) (U := U) (F := F) hM fun _ _ y _ => h y
  have h1 := ENNReal.tendsto_ofReal (tendsto_shallow k g₀ U)
  have h2 : Tendsto (fun t : Run => ENNReal.ofReal (side g₀ ^ 3 * (12 / 2 ^ (t.g + 3)))) refineLimit
      (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h3 := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (f := Run.g) (fun t => Nat.le_add_right t.g 3) tendsto_mesh))
    simpa using (h3.const_div_atTop 12).const_mul (side g₀ ^ 3)
  have h3 := (ENNReal.Tendsto.const_mul h1 (.inr hM)).add
    (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h2 (.inr hM)) (.inr (ENNReal.natCast_ne_top U.card)))
  rw [ENNReal.ofReal_zero, mul_zero, mul_zero, zero_add] at h3
  refine (ENNReal.tendsto_nhds hX).mpr fun ε hε => ?_
  filter_upwards [h3.eventually (ge_mem_nhds hε), tendsto_mesh.eventually (eventually_ge_atTop g₀)]
    with t ht hg
  exact ⟨tsub_le_iff_right.mpr ((fit_ge hg hF h (t.cells_sub k _ U)).trans (add_le_add_right ht _)),
    ((fit_mono (t.cells_sub k _ _)).trans (fit_le hg hF)).trans le_self_add⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
