module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Cauchy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed small disk for sparse readings gives subexponential cost on moving boxes and uniform coefficients on translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric Real
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {s : ℝ}

structure Tube (T : ℕ → Tilt A) (s : ℝ) : Prop where
  positive : 0 < s
  regular : ∀ m, ∀ {V : Finset Site} {f : Test A}, Reads V f →
    DifferentiableOn ℂ ((T m).mean ∅ f) (ball 0 s)
  fixed : ∀ {V : Finset Site} {f : Test A}, Reads V f → ∃ M : ℝ, ∀ x : Site,
    ∀ᶠ m in atTop, ∀ z ∈ sphere (0:ℂ) (s/2), ‖(T m).mean ∅ (f ∘ Reference.shift x) z‖ ≤ M
  sparse : ∀ p : ℕ, ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
    ∀ {V : Finset Site}, V ⊆ window n → V.card ≤ p → ∀ {f : Test A}, Reads V f →
    ∀ z ∈ ball (0:ℂ) s, ‖(T m).mean ∅ f z‖ ≤ M * exp (C * ‖z‖ * m)

theorem Tube.bounded (h : Tube T s) (hc : CauchyRate T) : Bounded (series T) := by
  intro V f hf k
  obtain ⟨M,hm⟩ := h.fixed hf
  refine ⟨M/(s/2)^k,fun x => le_of_tendsto (hc.tends (hf.shift x) k).abs ?_⟩
  filter_upwards [hm x] with m he
  exact jet_le (h.regular m (hf.shift x)) (half_pos h.positive) (half_lt_self h.positive) he k

theorem jet_cap {f : ℂ → ℂ} {R M u : ℝ} {k : ℕ} (hf : DifferentiableOn ℂ f (ball 0 s))
    (hr : 0 < R) (hs : R < s) (h₁ : R ≤ 1) (hm : 0 ≤ M)
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ M * u) (hu : 0 ≤ u) (j : ℕ) (hj : j ≤ k) :
    |jet f j| ≤ (M / R^k) * u := by
  refine (jet_le hf hr hs hb j).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg hm hu) (by positivity)
    (pow_le_pow_of_le_one hr.le h₁ hj)

theorem Tube.small (h : Tube T s) (p k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m → ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |jet ((T m).mean ∅ f) r| ≤ exp (ε*m) := by
  obtain ⟨M,C,hm,hc,he⟩ := h.sparse p
  let R := min (min 1 (s/2)) (ε/2/C)
  have hr : 0 < R := lt_min (lt_min one_pos (half_pos h.positive)) (div_pos (half_pos hε) hc)
  have hs : R < s := lt_of_le_of_lt ((min_le_left ..).trans (min_le_right ..)) (half_lt_self h.positive)
  have h₁ : R ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : C * R ≤ ε/2 := (le_div_iff₀' hc).mp (min_le_right ..)
  filter_upwards [he,absorb (half_lt_self hε) (M/R^k)] with m hn hb n hnm r hr' f hf
  obtain ⟨V,hV,hc',hf⟩ := hf
  refine (jet_cap (h.regular m hf) hr hs h₁ hm ?_ (exp_pos _).le r hr').trans hb
  intro z hz
  refine (hn n hnm hV (by omega) hf z (sphere_subset_ball hs hz)).trans ?_
  rw [show ‖z‖ = R by simpa [Metric.mem_sphere] using hz]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
