module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Exhaustion by finite intervals with fixed margins. The rate at which
the gain was proved need not be the rate used in the motion equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ c A η ℓ : ℝ} {E : Correction Y F O m b t₀}

private theorem Increment.bounded (h : Increment E c A) {L R : ℝ}
    (hT : E.T ≤ L) (hO : ∀ s ∈ Icc L R, Y s ∈ O)
    {p r : ℕ} (hpr : p ≤ r) (hp : max 0 E.D ≤ (p : ℝ) - L) (hr : max 0 E.D ≤ R - r) :
    squares (exponential b t₀ E.ν) p r ≤ (2 * E.M + A *
      (2 * ((∑' n : ℕ, error E.β n ^ 2) + mass E.ν + mass E.ν) + E.B ^ 2 + E.B ^ 2)) / c := by
  obtain ⟨hp₀, hp'⟩ := max_le_iff.mp hp
  obtain ⟨hr₀, hr'⟩ := max_le_iff.mp hr
  have h₁ := E.bounded L R hT hO p hp' (hr'.trans (sub_le_sub_left (Nat.cast_le.mpr hpr) _))
  have h₂ := E.bounded L R hT hO r (hp'.trans (sub_le_sub_right (Nat.cast_le.mpr hpr) _)) hr'
  have hB (t : ℝ) : exponential b t₀ E.ν t ^ 2 ≤ E.B ^ 2 :=
    pow_le_pow_left₀ (exponential_nonneg E.rate.le E.nonneg E.bound _)
      (exponential_le E.rate.le E.nonneg E.bound _) _
  have hs := squares_sigma_bounded E.power E.rate (sub_nonneg.mp hp₀) (sub_nonneg.mp hr₀)
  rw [le_div_iff₀' h.gain]
  refine le_trans ?_ ((h.estimate L R hT hO p r hpr hp' hr').trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs (hB p)) (hB r)) h.loss)))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (exponential_nonneg E.rate.le E.nonneg E.bound _)
        (le_add_of_nonneg_right (sigma_pos _ _ _ _ _).le) _) h.gain.le
  · linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

/-- A single fixed starting time works for every finite terminal time. -/
theorem Increment.summable (h : Increment E c A) (hO : ∀ᶠ t in atTop, Y t ∈ O) :
    Summable (fun n : ℕ => exponential b t₀ E.ν n ^ 2) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((eventually_ge_atTop E.T).and hO)
  obtain ⟨p, hp⟩ := exists_nat_gt (max 0 E.D + L)
  apply (summable_nat_add_iff p).mp
  refine summable_of_sum_range_le (fun _ => sq_nonneg _) (c := (2 * E.M + A *
    (2 * ((∑' n : ℕ, error E.β n ^ 2) + mass E.ν + mass E.ν) + E.B ^ 2 + E.B ^ 2)) / c) ?_
  intro n
  let r := p + n
  have ht := h.bounded (hL L le_rfl).1
    (R := max 0 E.D + r) (fun s hs => (hL s hs.1).2)
    (Nat.le_add_right p n) (le_sub_iff_add_le.mpr hp.le) (le_sub_iff_add_le.mpr le_rfl)
  rw [squares, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at ht
  simpa only [Nat.add_comm p] using ht

theorem Increment.summable_rate (h : Increment E c A) (hO : ∀ᶠ t in atTop, Y t ∈ O)
    (hη : 0 < η) : Summable (fun n : ℕ => exponential b t₀ η n ^ 2) :=
  summable_exponential E.rate.le hη E.nonneg E.bound (h.summable hO)

/-- The full continuous square integral and the two comparisons on
any positive mesh, ready for the selection argument. -/
theorem Increment.envelope (h : Increment E c A) (hO : ∀ᶠ t in atTop, Y t ∈ O)
    (hη : 0 < η) (hℓ : 0 < ℓ) : Envelope (exponential b t₀ η) ℓ :=
  envelope_exponential hη.le E.nonneg E.bound (h.summable_rate hO hη) hℓ

/-- On late interior intervals the total quadratic remainder tends
to zero even if the intervals grow arbitrarily fast. -/
theorem Increment.tendsto_squares (h : Increment E c A) (hO : ∀ᶠ t in atTop, Y t ∈ O)
    (hη : 0 < η) {p r : ℕ → ℕ} {L R : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hpr : ∀ᶠ i in atTop, p i ≤ r i)
    (hL : Tendsto (fun i => (p i : ℝ) - L i) atTop atTop)
    (hR : Tendsto (fun i => R i - (r i : ℝ)) atTop atTop) :
    Tendsto (fun i => squares (amplitude b t₀ E.β η (L i) (R i)) (p i) (r i)) atTop (𝓝 0) := by
  have ht := (h.summable_rate hO hη).hasSum.tendsto_sum_nat
  have hd := (ht.comp (tendsto_atTop_mono' atTop hpr hp)).sub (ht.comp hp)
  rw [sub_self] at hd
  have hs := (hd.add (tendsto_squares_sigma E.power hη hp hpr hL hR)).const_mul 2
  rw [add_zero, mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => squares_nonneg _ _ _) ?_
  filter_upwards [hpr] with i hi
  have he : squares (exponential b t₀ η) (p i) (r i) =
      (∑ j ∈ Finset.range (r i), exponential b t₀ η j ^ 2) -
      ∑ j ∈ Finset.range (p i), exponential b t₀ η j ^ 2 :=
    Finset.sum_Ico_eq_sub _ hi
  simp only [Function.comp_apply, ← he, squares, Finset.mul_sum, mul_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by rw [← mul_add]; exact add_sq_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
