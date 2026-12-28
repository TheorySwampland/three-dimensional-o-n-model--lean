module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The finite-arm estimate after averaging the two time labels.
The tail threshold may depend on the relative arm length. To express the
liminf in the reals, a fixed-angle realization supplies arbitrarily late
upper bounds through the local derivative inequality. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Filter Set MeasureTheory Real
open scoped Topology

variable {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ} {z c C : ℝ} {t : ℕ → ℝ} {u a : ℝ}

/-- At any fixed arm length below one, choose one admissible angle.
A point of time derivative at most one occurs after every time threshold,
as otherwise the table would grow past its cofinal upper bound. -/
theorem Secant.cobounded (h : Secant F G z c C) (ht : Tendsto t atTop atTop)
    (hr : ReadingLimit (table F z) t u a) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    IsCoboundedUnder (· ≥ ·) atTop (G v) := by
  have hsmall : ∀ᶠ i in atTop, arm i ≤ v :=
    (arm_tendsto.mono_right nhdsWithin_le_nhds).eventually_le_const hv
  obtain ⟨i, hi, hvisit⟩ := (hsmall.and (hr 1 zero_lt_one)).exists
  let x := aperture z i
  have hx : x ≤ z := sub_le_self _ (mul_nonneg (by norm_num) (Nat.cast_nonneg i))
  have hder (s : ℝ) : HasDerivAt (table F z i) (fderiv ℝ F (s, x) (1, 0)) s :=
    (h.diff _ _ hx).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  refine IsCoboundedUnder.of_frequently_le (a := (1 + C * exp x ^ (1 / 32 : ℝ)) / (π / 2))
    (frequently_atTop.mpr fun l => ?_)
  have ht' := tendsto_atTop_add_const_right atTop u ht
  obtain ⟨n, hn, hvn⟩ := ((ht'.eventually_ge_atTop
    (max (l + 1) (l + a + 1 - table F z i l))).and hvisit).exists
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hlt : l < t n + u := by linarith only [hn₁]
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (table F z i) hlt
    (fun r _ => (hder r).continuousAt.continuousWithinAt)
    (fun r _ => (hder r).differentiableAt.differentiableWithinAt)
  have hle : fderiv ℝ F (s, x) (1, 0) ≤ 1 := by
    rw [← (hder s).deriv, he]
    apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    linarith only [hn₂, (abs_lt.mp hvn).2]
  have hfit : exp x ^ (1 / 16 : ℝ) ≤ v :=
    (arm_bounds (i := i) h.small le_rfl).1.trans hi
  refine ⟨s, hs.1.le, (le_div_iff₀' (half_pos pi_pos)).mpr ?_⟩
  linarith only [h.lower s x v hx hfit hv', hle, mul_nonneg h.speed (h.angular s x hx)]

namespace Pulse

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R B K H E : ℝ} {L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}

/-- The translated labels need not be independent. The sum has no factor
one half, since it is the sum of the deficits on the two arms. -/
def Average (L : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (ρ : Measure Ω) (x y : Ω → ℝ) : Prop :=
  ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ᶠ s in atTop,
    let f := fun r => L v (s + x r) - X (s + x r) + (L v (s + y r) - X (s + y r))
    Integrable f ρ ∧ G v s = ∫ r, f r ∂ρ

/-- The same time threshold works for both translated arms and all the
labels in their support. The factor two comes from the two summands. -/
theorem Lattice.averaged (h : Lattice L X B K H E)
    (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R) (havg : Average L X G ρ x y) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ v in 𝓝[>] (0 : ℝ), TailLower (G v) (-(2 * A * v ^ exponent)) := by
  obtain ⟨A, hA, hl⟩ := h.lower hK hH hE
  refine ⟨A, hA, ?_⟩
  filter_upwards [havg, self_mem_nhdsWithin] with v hg hv b hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl v hv (b / 2) (by linarith only [hb]))
  filter_upwards [hg, eventually_ge_atTop (N + R)] with s hs hNs
  rw [hs.2]
  have hpoint (w : ℝ) (hw : |w| ≤ R) : b / 2 ≤ L v (s + w) - X (s + w) :=
    hN _ (by linarith only [hNs, (abs_le.mp hw).1])
  have hle := integral_mono_ae (integrable_const b) hs.1 <| by
    filter_upwards [hxy] with r hr
    exact (add_halves b).symm.le.trans (add_le_add (hpoint _ hr.1) (hpoint _ hr.2))
  simpa using hle

/-- The finite-arm hypothesis used by the global argument follows from
the two word estimates on every limiting profile and a single shifted
realization of the fixed-angle readings. -/
theorem Lattice.liminf (h : Lattice L X B K H E)
    (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R) (havg : Average L X G ρ x y)
    (hs : Secant F G z c C) (ht : Tendsto t atTop atTop)
    (hr : ReadingLimit (table F z) t u a) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(A * v ^ exponent) ≤ Filter.liminf (G v) atTop := by
  obtain ⟨A, hA, hl⟩ := h.averaged hK hH hE hxy havg
  refine ⟨2 * A, mul_pos two_pos hA, ?_⟩
  filter_upwards [hl, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1))] with v hv hv₀ hv₁
  exact hv.real (hs.cobounded ht hr hv₀ hv₁.le)

end Pulse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
