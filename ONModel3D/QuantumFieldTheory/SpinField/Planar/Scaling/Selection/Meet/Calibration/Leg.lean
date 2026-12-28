module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize one true sphere reading, change the physical unit,
and move from the rounded center to the requested magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p f q : Ω → ℝ} {a b u d ε η Δ σ r ℓ K L : ℝ}

/-- Recover a single point from the calibrated marker in three steps.
Only the first two require the pair calibration. -/
theorem Ratio.change (h : Ratio a b d)
    (hk : 0 ≤ K) (he : 0 ≤ ε) (hη : 0 ≤ η) (hp : Second μ p K)
    (hf : Second μ (b⁻¹ • f - p) ε) (hg : Second μ (p-q) η) :
    Second μ (a⁻¹ • f - q) (2*ε + 2*d*K + η) := by
  have ha := h.positive
  have hb := h.leading
  have hd : 0 ≤ d := (abs_nonneg _).trans h.relative
  have h₁ := enlarge (multiply (b/a) hf he) (by positivity)
    (mul_le_mul_of_nonneg_right
      ((abs_of_pos (div_pos hb ha)).le.trans h.upper) he)
  have h₂ := enlarge (multiply (b/a-1) hp hk) (by positivity)
    (mul_le_mul_of_nonneg_right h.inverse hk)
  have eq : a⁻¹ • f - q = (b/a) • (b⁻¹ • f - p) + (b/a-1) • p + (p-q) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
    field_simp
    ring
  rw [eq]
  exact add (add h₁ h₂ (by positivity) (by positivity)) hg (by positivity) hη

/-- All errors are measured using the same ratio r of mesh to
separation, and one gap independent of the position and depth. -/
structure Leg (μ : Measure Ω) (f q : Ω → ℝ) (u r ℓ Δ σ K L : ℝ) : Prop where
  pair : ReferencePair μ u r ℓ Δ σ K L
  center : ∃ (p : Ω → ℝ) (v : ℝ), Projection μ f p r ℓ Δ σ K ∧
    Motion μ p q v Δ ∧ |v| ≤ L*r

def legCost (K L : ℝ) := 2*K + 2*pairCost K L*K + 8*K*L

theorem legCost_nonneg (hk : 0 ≤ K) (hl : 0 ≤ L) : 0 ≤ legCost K L := by
  unfold legCost pairCost
  positivity

theorem Leg.error (h : Leg μ f q u r ℓ Δ σ K L) (hs : pairCost K L * r ^ σ ≤ 1/2) :
    Second μ ((√u)⁻¹ • f - q) (legCost K L * r ^ σ) := by
  obtain ⟨p,v,hp,hm,hd⟩ := h.center
  have hv := hm.error h.pair.dimension h.pair.upper (hd.trans h.pair.distance) hp.point
  have hk := hp.budget
  have hl := h.pair.rounding
  have ht := Real.rpow_nonneg hp.scale.le σ
  have hu := (h.pair.ratio hs).change hk (by positivity) (by positivity) hp.point hp.error hv
  refine enlarge hu ?_ ?_
  · unfold pairCost
    positivity
  have hr : r ≤ r ^ σ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hp.scale hp.upper h.pair.small
  have hx := hd.trans (mul_le_mul_of_nonneg_left hr hl)
  unfold legCost
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 8*K)]

theorem Leg.sphere (h : Leg μ f q u r ℓ Δ σ K L)
    (hs : pairCost K L * r ^ σ ≤ 1/2) (hl : 1 ≤ ℓ * d) :
    r^Δ / √u ≤ 2*d := by
  have hu := h.pair.ratio hs
  have h₀ := hu.positive
  have hd := h.center.choose_spec.choose_spec.1.leading
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_div_assoc]
  exact hu.upper.trans (by linarith only [hl])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
