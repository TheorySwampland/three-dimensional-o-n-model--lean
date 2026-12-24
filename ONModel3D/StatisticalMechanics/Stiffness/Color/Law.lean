module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Griffiths
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The infinite-volume law of the signs of one colour. The two-point functions
and the means are limits of the finite boxes with positive exterior signs. They
increase with the amplitudes and with the field, and they are bounded by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Mark (signMean)
open scoped Topology

variable {β s s' : ℝ} {a a' : Site → ℝ} {Λ : Finset Site} {x y : Site}

/-- The expectation in a box with positive exterior signs. -/
abbrev plusBox (β s : ℝ) (a : Site → ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) : ℝ :=
  Frozen.plus Λ (Frozen.bond β a) (Frozen.site s a) F

theorem tinted_true (a : Site → ℝ) : tinted (fun _ => true) a = a :=
  funext fun x => by simp [tinted, sign]

theorem plusBox_eq (β s : ℝ) (a : Site → ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    plusBox β s a Λ F = signMean (inner β Λ) (outer β s Λ a)
      (fun u => F (filled (fun _ => true) u)) (within Λ a) := by
  rw [plusBox, Frozen.plus, sample_eq, tinted_true]

theorem sign_filled (hx : x ∈ Λ) (τ : Site → Bool) (u : ↥Λ → ℤˣ) :
    sign (filled τ u x) = ((u ⟨x, hx⟩ : ℤ) : ℝ) := by
  rw [filled, Frozen.merge_in _ _ hx, sign_unitEquiv_symm]

theorem plusBox_sign (hx : x ∈ Λ) : plusBox β s a Λ (fun ω => sign (ω x)) =
    signMean (inner β Λ) (outer β s Λ a) (word (Pi.single ⟨x, hx⟩ 1)) (within Λ a) := by
  rw [plusBox_eq]
  exact congrArg (signMean _ _ · _) (funext fun u => by rw [sign_filled hx, word_single])

theorem plusBox_pair (hx : x ∈ Λ) (hy : y ∈ Λ) :
    plusBox β s a Λ (fun ω => sign (ω x) * sign (ω y)) =
      signMean (inner β Λ) (outer β s Λ a)
        (word (Pi.single ⟨x, hx⟩ 1 + Pi.single ⟨y, hy⟩ 1)) (within Λ a) := by
  rw [plusBox_eq]
  exact congrArg (signMean _ _ · _) (funext fun u => by
    rw [sign_filled hx, sign_filled hy, word_add, word_single, word_single])

theorem continuous_pair (x y : Site) : Continuous fun ω : Site → Bool => sign (ω x) * sign (ω y) :=
  (Frozen.continuous_sign x).mul (Frozen.continuous_sign y)

theorem tendsto_plusBox (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    Tendsto (fun Λ => plusBox β s a Λ F) atTop (𝓝 (∫ ω, F ω ∂(Frozen.law β s a).toMeasure)) :=
  Frozen.tendsto_plus (Frozen.bond_nonneg hβ ha) _ hF

theorem magnet_le_plusBox (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (Λ : Finset Site) (x : Site) :
    magnet β s a x ≤ plusBox β s a Λ fun ω => sign (ω x) :=
  Frozen.state_le_plus (Frozen.bond_nonneg hβ ha) _ (Frozen.continuous_sign x)
    (fun _ _ h => Frozen.sign_mono (h x)) Λ

theorem outer_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (i : ↥Λ) :
    0 ≤ outer β s Λ a i :=
  add_nonneg hs (Finset.sum_nonneg fun y _ => mul_nonneg hβ (ha y))

theorem abs_outer_le (hβ : 0 ≤ β) (hs : |s| ≤ s') (h : ∀ x, |a x| ≤ a' x) (i : ↥Λ) :
    |outer β s Λ a i| ≤ outer β s' Λ a' i := by
  refine (abs_add_le _ _).trans (add_le_add hs ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun y _ => ?_)))
  rw [abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left (h y) hβ

theorem abs_inner_le (hβ : 0 ≤ β) (i j : ↥Λ) : |inner β Λ i j| ≤ inner β Λ i j :=
  (abs_of_nonneg (inner_nonneg hβ i j)).le

private theorem signMean_mono (hβ : 0 ≤ β) (hs : |s| ≤ s') (h : ∀ x, |a x| ≤ a' x)
    (p : ↥Λ → ℕ) : signMean (inner β Λ) (outer β s Λ a) (word p) (within Λ a) ≤
      signMean (inner β Λ) (outer β s' Λ a') (word p) (within Λ a') :=
  (le_abs_self _).trans (abs_word_le (abs_inner_le hβ) (abs_outer_le hβ hs h) (fun i => h i) p)

/-- The mean signs increase with the amplitudes and the field. -/
theorem magnet_mono (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs' : s ≤ s') (ha : ∀ x, 0 ≤ a x)
    (h : ∀ x, a x ≤ a' x) (x : Site) : magnet β s a x ≤ magnet β s' a' x := by
  refine le_of_tendsto_of_tendsto (tendsto_plusBox hβ ha s (Frozen.continuous_sign x))
    (tendsto_plusBox hβ (fun x => (ha x).trans (h x)) s' (Frozen.continuous_sign x)) ?_
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (Finset.mem_singleton_self x)
  simp only [plusBox_sign hx]
  exact signMean_mono hβ (by rwa [abs_of_nonneg hs]) (fun x => by rw [abs_of_nonneg (ha x)]; exact h x) _

/-- The two-point functions increase with the amplitudes and the field. -/
theorem correlation_mono (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs' : s ≤ s') (ha : ∀ x, 0 ≤ a x)
    (h : ∀ x, a x ≤ a' x) (x y : Site) : correlation β s a x y ≤ correlation β s' a' x y := by
  refine le_of_tendsto_of_tendsto (tendsto_plusBox hβ ha s (continuous_pair x y))
    (tendsto_plusBox hβ (fun x => (ha x).trans (h x)) s' (continuous_pair x y)) ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  simp only [plusBox_pair hx hy]
  exact signMean_mono hβ (by rwa [abs_of_nonneg hs]) (fun x => by rw [abs_of_nonneg (ha x)]; exact h x) _

theorem integrable_law (β s : ℝ) (a : Site → ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Integrable F (Frozen.law β s a).toMeasure := Frozen.integral_test _ hF

theorem magnet_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x : Site) :
    0 ≤ magnet β s a x := by
  refine ge_of_tendsto (tendsto_plusBox hβ ha s (Frozen.continuous_sign x)) ?_
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  rw [plusBox_sign (hΛ (Finset.mem_singleton_self x))]
  exact word_nonneg (inner_nonneg hβ) (outer_nonneg hβ hs ha) (fun i => ha i) _

theorem abs_integral_law_le {F : (Site → Bool) → ℝ} {B : ℝ} (hF : ∀ ω, |F ω| ≤ B) :
    |∫ ω, F ω ∂(Frozen.law β s a).toMeasure| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := (Frozen.law β s a).toMeasure) (f := F)
    (Eventually.of_forall hF)
  simpa using h

theorem abs_magnet_le_one (β s : ℝ) (a : Site → ℝ) (x : Site) : |magnet β s a x| ≤ 1 :=
  abs_integral_law_le fun _ => (Frozen.sign_abs _).le

theorem abs_correlation_le_one (β s : ℝ) (a : Site → ℝ) (x y : Site) :
    |correlation β s a x y| ≤ 1 :=
  abs_integral_law_le fun _ => by rw [abs_mul, Frozen.sign_abs, Frozen.sign_abs, one_mul]

theorem magnet_le_one (β s : ℝ) (a : Site → ℝ) (x : Site) : magnet β s a x ≤ 1 :=
  (le_abs_self _).trans (abs_magnet_le_one β s a x)

theorem correlation_le_one (β s : ℝ) (a : Site → ℝ) (x y : Site) : correlation β s a x y ≤ 1 :=
  (le_abs_self _).trans (abs_correlation_le_one β s a x y)

theorem correlation_comm (β s : ℝ) (a : Site → ℝ) (x y : Site) :
    correlation β s a x y = correlation β s a y x := by
  simp only [correlation, mul_comm]

theorem correlation_self (β s : ℝ) (a : Site → ℝ) (x : Site) : correlation β s a x x = 1 := by
  have h (ω : Site → Bool) : sign (ω x) * sign (ω x) = 1 := by rw [← sq, sign_sq]
  simp only [correlation, h, integral_const, probReal_univ, one_smul]

theorem covariance_comm (β s : ℝ) (a : Site → ℝ) (x y : Site) :
    covariance β s a x y = covariance β s a y x := by
  rw [covariance, covariance, correlation_comm, mul_comm (magnet _ _ _ x)]

/-- The truncated two-point function is nonnegative. -/
theorem covariance_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    0 ≤ covariance β s a x y := by
  refine sub_nonneg.mpr (le_of_tendsto_of_tendsto
    ((tendsto_plusBox hβ ha s (Frozen.continuous_sign x)).mul
      (tendsto_plusBox hβ ha s (Frozen.continuous_sign y)))
        (tendsto_plusBox hβ ha s (continuous_pair x y)) ?_)
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  simp only [plusBox_sign hx, plusBox_sign hy, plusBox_pair hx hy]
  exact word_mul_le (inner_nonneg hβ) (outer_nonneg hβ hs ha) (fun i => ha i) _ _

theorem covariance_le_one (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    covariance β s a x y ≤ 1 :=
  (sub_le_self _ (mul_nonneg (magnet_nonneg hβ hs ha x) (magnet_nonneg hβ hs ha y))).trans
    (correlation_le_one β s a x y)

theorem magnet_mul_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    magnet β s a x * magnet β s a y ≤ correlation β s a x y :=
  sub_nonneg.mp (covariance_nonneg hβ hs ha x y)

theorem correlation_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    0 ≤ correlation β s a x y :=
  (mul_nonneg (magnet_nonneg hβ hs ha x) (magnet_nonneg hβ hs ha y)).trans
    (magnet_mul_le hβ hs ha x y)

/-- A neighbour with a large mean sign. -/
theorem tanh_mul_magnet_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x)
    (h : y ∈ adjacent x) :
    Real.tanh (β * (a x * a y)) * magnet β s a y ≤ magnet β s a x := by
  refine le_of_tendsto_of_tendsto ((tendsto_plusBox hβ ha s (Frozen.continuous_sign y)).const_mul _)
    (tendsto_plusBox hβ ha s (Frozen.continuous_sign x)) ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  have hn : (⟨x, hx⟩ : ↥Λ) ≠ ⟨y, hy⟩ := fun he =>
    Directional.not_adjacent x (by have := congrArg Subtype.val he; simp only at this; rwa [← this] at h)
  have hc : inner β Λ ⟨x, hx⟩ ⟨y, hy⟩ = β := ite_eq_left h
  simp only [plusBox_sign hx, plusBox_sign hy]
  have := tanh_mul_le (inner_symm β Λ) (inner_nonneg hβ) (outer_nonneg hβ hs ha)
    (a := within Λ a) (fun i => ha i) hn
  rwa [hc] at this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
