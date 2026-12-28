module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the level estimates to a positive realization. Both the number
of cells and the number of levels may tend to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter Real
open scoped Topology

/-- Restriction of a real source functional to the line of a test. -/
def line (M : SpinTest 2 → ℝ) : Source := fun f t => M (t • f)

namespace Tilt

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]

/-- Finite data needed from the tuning of the source and the comparison
of scalar corrections. Only the zero-source weights and the first
response are used in constructing the physical samples. -/
structure Calibration (T : ∀ n, Tilt (Ω n)) (p : Seminorm ℝ (SpinTest 2))
    (M : SpinTest 2 → ℝ) where
  b : ℝ
  d : ℝ
  σ : ℝ
  C : ℝ
  scale : 1 < b
  decay : 0 < σ
  exponent : σ < 2*d - 3
  nonneg : 0 ≤ C
  continuous : Continuous p
  envelope : ∀ f, p f ≤ 1 → M f ≤ C
  count : ∀ᶠ n in atTop, ((T n).size : ℝ) ≤ C * (b ^ 3) ^ n
  weight : ∀ᶠ n in atTop, ∀ i x, 1/2 ≤ (T n).weight i x
  linear : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ i x,
    |(T n).response i x f| ≤ C * (b ^ (-d)) ^ n
  layers : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 →
    Layers n C (b ^ 3 * (b ^ (-d)) ^ 2) (b ^ (-σ))
      ((T n).partition f) ((T n).partition 0) (M f)

namespace Calibration

variable {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)}
    {M : SpinTest 2 → ℝ} (L : Calibration T p M)

def cost (n : ℕ) := ((T n).size : ℝ) * (2 * (L.C * (L.b ^ (-L.d)) ^ n)) ^ 2

private theorem volume_nonneg : 0 ≤ L.b ^ 3 * (L.b ^ (-L.d)) ^ 2 :=
  mul_nonneg (pow_nonneg (zero_lt_one.trans L.scale).le _) (sq_nonneg _)

theorem small : Small T p L.cost := by
  refine small_of_cells L.weight L.linear ?_
  obtain ⟨hδ, hρ⟩ := source_exponent L.scale L.decay L.exponent
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one L.volume_nonneg
    (hδ.trans hρ)).const_mul (L.C ^ 3)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
  filter_upwards [L.count] with n hn
  refine (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_
  rw [mul_pow (L.b ^ 3), mul_pow L.C, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  ring

include L in
theorem ratio_limit : RatioLimit T (line M) := by
  intro f
  obtain ⟨hδ, hρ⟩ := source_exponent L.scale L.decay L.exponent
  have hc : Tendsto (fun t : ℝ => p (t • f)) (𝓝 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => p (t • f)) :=
      L.continuous.comp (continuous_id.smul continuous_const)
    simpa using ht.tendsto 0
  filter_upwards [hc.eventually_le_const zero_lt_one] with t ht
  exact Layers.limit (Z := fun n => (T n).partition (t • f)) (W := fun n => (T n).partition 0)
    L.nonneg L.volume_nonneg hδ hρ (L.layers.mono fun n hn => hn _ ht)

theorem ratio_bound :
    ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → (T n).ratio f ≤ L.C * exp 1 := by
  obtain ⟨hδ, hρ⟩ := source_exponent L.scale L.decay L.exponent
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (L.volume_nonneg.trans hδ.le) hρ).comp (tendsto_add_atTop_nat 1)
  have hu := (ht.div_const (L.b ^ (-L.σ) - L.b ^ 3 * (L.b ^ (-L.d)) ^ 2)).const_mul L.C
  rw [zero_div, mul_zero] at hu
  filter_upwards [hu.eventually_le_const zero_lt_one, L.layers] with n hn hl
  intro f hf
  refine ((hl f hf).bounds L.nonneg L.volume_nonneg hδ).2.trans ?_
  exact mul_le_mul (L.envelope f hf) (exp_le_exp.mpr hn) (exp_pos _).le L.nonneg

variable [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]

include L in
/-- The real source functional is realized by a sequence of actual
probability experiments, with all window choices made after the tilt. -/
theorem trials : Trials (line M) :=
  L.small.trials L.continuous L.ratio_limit (mul_nonneg L.nonneg (exp_pos _).le) L.ratio_bound

end Calibration
end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
