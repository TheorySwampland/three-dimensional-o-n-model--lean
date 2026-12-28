module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Criterion

/-!
# Uniform holomorphic charts imply all separated difference bounds

The same approximation at lattice nodes controls every fixed list of
differences. Its nodal errors may vanish faster than every power of the
spacing, in particular exponentially in the reciprocal spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

namespace Difference

variable {n : ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin n → Site) → ℝ}

/-- Losses of a factor two per difference and one inverse power of the
spacing still leave vanishing errors. -/
def Rapid (a : ℕ → Spacing) (ε : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Tendsto (fun k => (2 / (a k).val) ^ m * ε k) atTop (𝓝 0)

theorem rapid_exp (ha : Vanishing a) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    Rapid a (fun k => M * Real.exp (-c / (a k).val)) := by
  intro m
  have ha' : Tendsto (fun k => (a k).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun k => (a k).property⟩
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) c hc).comp
    (tendsto_inv_nhdsGT_zero.comp ha')).const_mul (2 ^ m * M)
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, Real.rpow_natCast, div_eq_mul_inv,
    mul_pow]
  ring

/-- Uniform locality is required at the centers of a compact separated set.
The interpolation itself can depend on the center and on the mesh. -/
def HasCharts (a : ℕ → Spacing) (F : ℕ → (Fin n → Site) → ℝ) : Prop :=
  ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
    ∃ (r M : ℝ) (ε : ℕ → ℝ), 0 < r ∧ 0 ≤ M ∧ Rapid a ε ∧
      ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ L →
        HasChart (a k) (F k) x r M (ε k)

theorem hasCharts_of_exp (ha : Vanishing a)
    (h : ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
      ∃ (r M c : ℝ), 0 < r ∧ 0 ≤ M ∧ 0 < c ∧
        ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ L →
          HasChart (a k) (F k) x r M (M * Real.exp (-c / (a k).val))) :
    HasCharts a F := by
  intro L hL hi
  obtain ⟨r, M, c, hr, hM, hc, he⟩ := h L hL hi
  exact ⟨r, M, _, hr, hM, rapid_exp ha hc M, he⟩

theorem HasCharts.next (h : HasCharts a F) (ha : Vanishing a) (p : Fin n × Fin 3) :
    HasCharts a (fun k x => (F k (x + step p) - F k x) / (a k).val) := by
  intro L hL hi
  obtain ⟨r, M, ε, hr, hM, hε, he⟩ := h L hL hi
  refine ⟨r / 2, 2 * M / (r / 2), fun k => (2 / (a k).val) * ε k, half_pos hr,
    by positivity, ?_, ?_⟩
  · intro m
    simpa only [pow_succ, mul_assoc] using hε (m + 1)
  filter_upwards [he, ha.eventually_lt_const (half_pos hr)] with k hk hk'
  exact fun x hx => (hk x hx).next hk' p

theorem HasCharts.differences (h : HasCharts a F) (ha : Vanishing a)
    (I : List (Fin n × Fin 3)) : HasCharts a (fun k => Fixed.differences (a k) I (F k)) := by
  induction I with
  | nil => exact h
  | cons p I ih => exact ih.next ha p

theorem HasCharts.locallyBounded (h : HasCharts a F) (ha : Vanishing a)
    (I : List (Fin n × Fin 3)) : LocallyBounded a F I := by
  intro L hL hi
  obtain ⟨r, M, ε, hr, hM, hε, he⟩ := h.differences ha I L hL hi
  have ht : Tendsto ε atTop (𝓝 0) := by simpa only [pow_zero, one_mul] using hε 0
  refine ⟨M + 1, by positivity, ?_⟩
  filter_upwards [he, ht.eventually_le_const one_pos] with k hk hk'
  exact fun x hx => ((hk x hx).bound hr).trans (add_le_add_right hk' _)

end Difference

/-- The chart input for basic schedules, without assumptions about their
limiting kernels. -/
def BasicChart (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ (n : ℕ) (s : Fin n → Slot),
    (∀ i, Allowed D a (s i)) → (∀ i c, BasicWidth (slotWidth (s i) c)) →
      Difference.HasCharts a (fun k => word ν Δ B z D (a k) k s)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {K : Correlations} {a : ℕ → Spacing}

theorem BasicChart.bound (h : BasicChart ν Δ B z D) : BasicBound ν Δ B z D :=
  fun a ha n s hs hW p I => (h a ha n s hs hW).locallyBounded ha (p :: p :: I)

/-- Transfer all derivative orders and all schedules from the local charts
and the zero-order limits of the basic words. -/
theorem separated_of_value_chart (hD : Calibrated ν Δ B z D)
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (hv : BasicValue ν Δ B z D K) (hc : BasicChart ν Δ B z D)
    (ha : Vanishing a) : Separated ν Δ B z D K a :=
  separated_of_value_bound hD hK hv hc.bound ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
