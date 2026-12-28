module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Result
import Mathlib.Tactic.Linarith

/-! Match the spherical constant to the angular potential using the
signed dyadic reading and an absolute bound on all angular meshes.
The source strength is sent to infinity last. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For each fixed source strength, retain the mesh-dependent signed
loop, its limiting remainder, and the estimate on the integral of its
absolute value. -/
structure Loop (ρ : Measure Ω) (V : ℝ → ℕ → Ω → ℝ) (r E : ℝ → ℝ) (m f : ℝ) : Prop where
  bound : ∀ᶠ T in atTop,
    IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ z, |V T n z| ∂ρ) ∧
      limsup (fun n => ∫ z, |V T n z| ∂ρ) atTop ≤ E T
  small : Tendsto E atTop (𝓝 0)
  dyadic : ∀ᶠ T in atTop, Tendsto (fun j : ℕ => ∫ z, V T (2 ^ j) z ∂ρ)
    atTop (𝓝 (2 * (m + f) + r T))
  remainder : Tendsto r atTop (𝓝 0)

/-- The dyadic signed values are controlled by the same all-mesh
bound. No limit of the absolute integrals is assumed. -/
theorem Loop.value {ρ : Measure Ω} {V : ℝ → ℕ → Ω → ℝ} {r E : ℝ → ℝ} {m f : ℝ}
    (h : Loop ρ V r E m f) : m = -f := by
  have hv : Tendsto (fun T => |2 * (m + f) + r T|) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.bound, h.dyadic, h.small.eventually_lt_const (half_pos hε)]
      with T hb hd hE
    have hl := eventually_lt_of_limsup_lt (hb.2.trans_lt hE) hb.1
    rw [Real.dist_eq, sub_zero, abs_abs]
    refine lt_of_le_of_lt (le_of_tendsto hd.abs ?_) (half_lt_self hε)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two).eventually hl]
      with j hj
    exact abs_integral_le_integral_abs.trans hj.le
  have hz := abs_eq_zero.mp (tendsto_nhds_unique
    (h.remainder.const_add (2 * (m + f))).abs hv)
  linarith only [hz]

variable {X : Type*} {K : Set X} {S : ℝ → X → X} {m : X → ℝ} {b : ℝ → ℝ} {t₀ : ℝ}

/-- The same constant works for every field, although each loop
experiment and the errors in the two estimates can depend on the field. -/
theorem Global.spherical (h : Global K S m b t₀) {f : X → ℝ} {ρ : X → Measure Ω}
    {V : X → ℝ → ℕ → Ω → ℝ} {r E : X → ℝ → ℝ}
    (hl : ∀ P ∈ fixed K S, Loop (ρ P) (V P) (r P) (E P) (m P) (f P)) :
    ∃ q : ℝ, ∀ P ∈ K, m P = -f P ∧ m P = q := by
  obtain ⟨q, hq⟩ := h.constant
  exact ⟨q, fun P hP => ⟨(hl P (h.stationary ▸ hP)).value, hq P hP⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
