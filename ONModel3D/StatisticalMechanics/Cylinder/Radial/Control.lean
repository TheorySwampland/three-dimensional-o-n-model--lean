module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Zero
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Drift
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Closing
import Mathlib.Tactic

/-! The total field at the lower end of the response window dominates every logarithmic cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open scoped Topology
open FixedCenter.Large (prismMap)
open Shape (widths width_pos)
open Excess (lower)
open PhaseDiagram (torusMean)

variable {N L : ℕ+} {β ρ m δ C V d : ℝ} {r : ℕ} [NeZero r]

/-- The variance input, measured in total-field units. -/
def Control (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ᶠ L in widths, ∀ H ∈ Set.Icc (C * Real.log L.val) (L.val : ℝ),
    spread N β (prismMap (r*L.val) L.val) H ≤ (V / L.val)^2

def Bias (N : ℕ+) (β ρ m δ : ℝ) (r : ℕ) [NeZero r] : Prop :=
  Tendsto (fun L => (L.val : ℝ) * lower δ L *
    ((∫ σ, ‖torusMean σ‖^2 ∂Shape.ensemble N L β ρ m r (lower δ L)) - m^2)) widths (𝓝 0)

def exposure (ρ m δ : ℝ) (r : ℕ) (L : ℕ+) :=
  (ρ * r / m) * ((L.val : ℝ) * lower δ L)

theorem exposure_law (N : ℕ+) (L : ℕ+) (β ρ m δ : ℝ) (r : ℕ) [NeZero r] :
    law N β (prismMap (r*L.val) L.val) (exposure ρ m δ r L) =
      Shape.ensemble N L β ρ m r (lower δ L) := by
  have he : exposure ρ m δ r L / Fintype.card (Periodic.T (r*L.val) L) =
      Shape.field L ρ m (lower δ L) := by
    rw [Shape.field, exposure, Shape.card_period]
    have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    have := width_pos L
    field_simp
  unfold law
  rw [he]

theorem Bias.tendsto (h : Bias N β ρ m δ r) :
    Tendsto (fun L => (L.val : ℝ) * lower δ L *
      (center N β (prismMap (r*L.val) L.val) (exposure ρ m δ r L) - m^2)) widths (𝓝 0) := by
  simp only [center, exposure_law, square]
  exact h

theorem Bias.unscaled (h : Bias N β ρ m δ r) (hδ : 0 < δ) (hd : δ < 1) :
    Tendsto (fun L => center N β (prismMap (r*L.val) L.val) (exposure ρ m δ r L))
      widths (𝓝 (m^2)) := by
  have h1 := (h.tendsto.div_atTop (Shape.Span.standard hδ hd).large).add_const (m^2)
  rw [zero_add] at h1
  refine h1.congr fun L => ?_
  rw [mul_div_cancel_left₀ _ (mul_pos (width_pos L) (Excess.lower_pos δ L)).ne', sub_add_cancel]

theorem log_le {c a : ℝ} (hC : 0 < C) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ L in widths, C * Real.log L.val ≤ c * (L.val:ℝ)^a := by
  filter_upwards [Skew.width_limit.eventually
    ((isLittleO_log_rpow_atTop ha).bound (div_pos hc hC))] with L h
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (width_pos L) a)] at h
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hC.le).trans_eq ?_
  field_simp

theorem placement (r : ℕ) [NeZero r] (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1)
    (hC : 0 < C) (V : ℝ) :
    ∀ᶠ L in widths, 0 ≤ C * Real.log L.val ∧ C * Real.log L.val ≤ exposure ρ m δ r L ∧
      exposure ρ m δ r L ≤ L.val ∧ C * Real.log L.val ≤ √(L.val:ℝ) * (m/2) ∧
      2 * V ≤ √(L.val:ℝ) := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hc : 0 < ρ * r / m := by positivity
  have h := (Excess.lower_small hδ).const_mul (ρ * r / m)
  rw [mul_zero] at h
  filter_upwards [log_le hC hc (sub_pos.mpr hd), h.eventually_lt_const zero_lt_one,
    log_le hC (half_pos hm) (by norm_num : (0:ℝ) < 1/2),
    (Real.tendsto_sqrt_atTop.comp Skew.width_limit).eventually_ge_atTop (2*V)] with L ha hb he hf
  refine ⟨mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast L.pos)), ?_, ?_, ?_, hf⟩
  · rwa [exposure, Shape.width_weight]
  · rw [exposure, mul_left_comm]
    exact mul_le_of_le_one_right (width_pos L).le hb.le
  · rwa [Real.sqrt_eq_rpow, mul_comm _ (m/2)]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
