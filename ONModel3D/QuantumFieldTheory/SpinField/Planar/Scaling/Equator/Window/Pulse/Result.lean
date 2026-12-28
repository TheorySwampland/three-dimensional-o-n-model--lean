module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Long
import Mathlib.Tactic.Linarith

/-! A common motion table for the short and repeated words yields
the finite-arm lower bound used by the angular argument. The cap growth
constant may depend on the particular trajectory, step, and width. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open Filter Set
open scoped Topology

/-- At each step and width the correction and the merging losses are
fixed before any period or repetition count is chosen. -/
def Tables (q : ℝ → ℝ) (z C H E : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h < H → ∀ ε : ℝ, 0 < ε → ε < E →
    ∃ (d : Path → Path → ℝ) (I : Path → ℝ), Motion d I q h ∧
      (∃ K : ℝ, 0 ≤ K ∧ Cap I K) ∧ Short I (C * h ^ 2 / ε) ∧ Long I h ε z C

variable {q : ℝ → ℝ} {z B C H E : ℝ} {F : ℝ → ℝ → ℝ} {X : ℝ → ℝ}

theorem Tables.words (h : Tables q z C H E) (hq : OrderedArm q) (hC : 0 ≤ C) :
    Words q z (5 / 2 * C) H E := by
  intro t ht ht' ε hε hε'
  obtain ⟨d, I, ha, ⟨K, hK, hc⟩, hs, hl⟩ := h t ht ht' ε hε hε'
  refine ⟨net d I (pulses period), ?_, ha.short_rate ht hε hs⟩
  linarith only [ha.long_rate hq ht hK hc hl, mul_nonneg hC (Real.sqrt_nonneg ε)]

theorem OrderedArm.of_limit {f : ℕ → ℝ → ℝ}
    (ho : ∀ᶠ n in atTop, OrderedArm (f n))
    (hl : TendstoLocallyUniformlyOn f q atTop (Ioi 0)) : OrderedArm q := by
  constructor
  · intro x hx
    exact ge_of_tendsto (hl.tendsto_at hx) (ho.mono fun _ h => h.nonneg x hx)
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto (hl.tendsto_at hy) (hl.tendsto_at hx)
      (ho.mono fun _ h => h.secant hx hy hxy)
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto ((hl.tendsto_at hx).const_mul x)
      ((hl.tendsto_at hy).const_mul y) (ho.mono fun _ h => h.arm hx hy hxy)

/-- It suffices to realize motion tables after taking the common
locally uniform arm and strip limits. No compactness assumption on
the set of finite arms is required. -/
theorem lattice_of_tables (hC : 0 ≤ C) (hs : ∀ᶠ s in atTop, X s ∈ Icc 0 B)
    (ho : ∀ᶠ s in atTop, OrderedArm (fun v => F v s))
    (ha : ∀ (t : ℕ → ℝ) (q : ℝ → ℝ) (z : ℝ), Tendsto t atTop atTop →
      Tendsto (X ∘ t) atTop (𝓝 z) →
      TendstoLocallyUniformlyOn (fun n v => F v (t n)) q atTop (Ioi 0) →
      Tables q z C H E) :
    Lattice F X B (5 / 2 * C) H E := by
  refine ⟨hs, ho, fun t q z ht hX hq => ?_⟩
  exact (ha t q z ht hX hq).words (OrderedArm.of_limit (ht.eventually ho) hq) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
