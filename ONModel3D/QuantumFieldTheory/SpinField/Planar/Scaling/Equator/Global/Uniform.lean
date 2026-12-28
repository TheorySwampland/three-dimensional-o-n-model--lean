module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Pair
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Choose

/-! Once all orbits are fixed and have the same potential, the
unaveraged angular measurements have a common late-time value.
Monotonicity in the aperture index makes the choice of aperture
independent of the subsequence realizing a magnetic field. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
  {S : ℝ → X → X} {m : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ}
  {b : ℝ → ℝ} {t₀ A ε q : ℝ}

namespace Global

private theorem near_orbit (h : Global K S m b t₀)
    (hv : PairLimit Y K S m V) (hq : ∀ P ∈ K, m P = q)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {P : X} (hP : P ∈ K)
    (hy : Tendsto (Y ∘ t) atTop (𝓝 P)) (A : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |V k (t i + x) (t i + y) - q| < ε := by
  have hf : P ∈ fixed K S := h.stationary ▸ hP
  have he : ∀ x y, (m (S x P) + m (S y P)) / 2 = q := by
    intro x y
    rw [hf.2 x, hf.2 y, hq P hP, add_self_div_two]
  simpa only [he] using hv t P hP ht hy A ε hε

/-- On each fixed table, late readings are bounded from below by
the common potential up to an arbitrarily small error. -/
theorem pair_lower (h : Global K S m b t₀)
    (hc : Trajectory Y K) (hv : PairLimit Y K S m V)
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hq : ∀ P ∈ K, m P = q) (k : ℕ) (A : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      -ε < V k (t + x) (t + y) - q := by
  by_contra hn
  choose t ht hb using fun n : ℕ => frequently_atTop.mp (not_eventually.mp hn) (n : ℝ)
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨P, hP, σ, hσ, hy⟩ := hc.extract ht'
  have ha := h.near_orbit hv hq (ht'.comp hσ.tendsto_atTop) hP hy A hε
  obtain ⟨j, hj, hk⟩ := (ha.and (eventually_ge_atTop k)).exists
  obtain ⟨i, hi⟩ := hj.exists
  exact hb (σ i) fun x y hx hy' =>
    (abs_lt.mp (hi x y hx hy')).1.trans_le (sub_le_sub (ho _ _ hk _ _) le_rfl)

/-- Uniform in both real labels. The late-time threshold may still
depend on the table. No joint limit over arbitrarily small apertures
at a prescribed lattice spacing is asserted. -/
theorem pair_uniform (h : Global K S m b t₀)
    (hc : Trajectory Y K) (hv : PairLimit Y K S m V)
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hq : ∀ P ∈ K, m P = q) (A : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ t in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |V k (t + x) (t + y) - q| < ε := by
  by_contra hn
  choose k hk hb using fun n : ℕ => frequently_atTop.mp (not_eventually.mp hn) n
  have late (n : ℕ) := ((not_eventually.mp (hb n)).and_eventually
    (h.pair_lower hc hv ho hq (k n) A hε))
  choose t ht hu using fun n : ℕ => frequently_atTop.mp (late n) (n : ℝ)
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨P, hP, σ, hσ, hy⟩ := hc.extract ht'
  have ha := h.near_orbit hv hq (ht'.comp hσ.tendsto_atTop) hP hy A hε
  obtain ⟨j, hj⟩ := ha.exists
  obtain ⟨i, hi, hji⟩ := (hj.and (hσ.tendsto_atTop.eventually_ge_atTop j)).exists
  apply (hu (σ i)).1
  intro x y hx hy'
  exact abs_lt.mpr ⟨(hu (σ i)).2 x y hx hy',
    (sub_le_sub (ho _ _ (hji.trans (hk _)) _ _) le_rfl).trans_lt
      (abs_lt.mp (hi x y hx hy')).2⟩

/-- Averaging any admissible label law recovers the same limit. -/
theorem angular_limit {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {M : ℕ → ℝ → ℝ}
    (h : Global K S m b t₀) (hc : Trajectory Y K) (hv : PairLimit Y K S m V)
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hq : ∀ P ∈ K, m P = q) (ha : LabelAverage V M ρ x y A) :
    Tendsto (Function.uncurry M) (atTop.curry atTop) (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [eventually_curry_iff]
  filter_upwards [ha.average, h.pair_uniform hc hv ho hq A (half_pos hε)] with k hk hu
  filter_upwards [hk, hu] with t ht ht'
  change dist (M k t) q < ε
  have he : (∫ _ : Ω, q ∂ρ) = q := by simp
  rw [Real.dist_eq, ht.2, ← he, ← integral_sub ht.1
    (integrable_const _), ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_)
    (by simpa using half_lt_self hε)
  filter_upwards [ha.support] with z hz
  rw [Real.norm_eq_abs]
  exact (ht' _ _ hz.1 hz.2).le

end Global

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
