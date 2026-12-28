module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
import Mathlib.Tactic.Linarith

/-! The averaged physical reading controls the shifted continuum
comparison without passing the derivative itself to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R : ℝ}

open Window (arm arm_tendsto)

namespace Secant

variable (H : Secant ν S p δ)

/-- The first arm gives a common lower bound, so a single correction
makes every translated field comparison nonnegative. -/
def padded (P : FieldLaw 2) (n : ℕ) (s : ℝ) : ℝ :=
  H.field n (Orbit.timeAct p s P) + |H.loss 0|

theorem padded_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (n : ℕ) (s : ℝ) :
    0 ≤ H.padded P n s := by
  have hm := Orbit.timeAct_mem hν hS hp hP s
  exact neg_le_iff_add_nonneg.mp ((neg_le_neg (le_abs_self _)).trans
    ((H.bound hm 0).trans (H.order _ hm (Nat.zero_le n))))

theorem continuous_padded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (n : ℕ) :
    Continuous (H.padded P n) :=
  ((H.continuous_field hν hS hp n).comp_continuous
    (Orbit.continuous_timeAct hν hS hp hP) (Orbit.timeAct_mem hν hS hp hP)).add continuous_const

/-- Restrict the averaged pulse to a compact window. After taking the
mesh small enough, one of the two arms already controls the shifted
continuum profile. The threshold can still depend on the fixed arm. -/
theorem average_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (hlat : H.lattice = sample L X) (hx : Measurable x)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Window.Pulse.Average L X G ρ x y) (a b : ℝ) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
      shifted ρ x (H.padded P n) s ≤ G (arm n) (t i + s) + 2 * (|H.loss 0| + 1) := by
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, hv, hl⟩
  filter_upwards [arm_tendsto.eventually ha] with n hn
  have hu := H.uniform hν hS hp ht hl n (isCompact_Icc (a := a - R) (b := b + R))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one,
    (tendsto_atTop_add_const_right atTop a ht).eventually_ge_atTop T] with i hi htime s hs
  obtain ⟨hraw, he⟩ := hT (t i + s) (htime.trans (add_le_add le_rfl hs.1))
  have hg := shifted_integrable hx (hxy.mono fun _ hz => hz.1) (H.continuous_padded hν hS hp hP n) s
  let D := 2 * (|H.loss 0| + 1)
  change _ ≤ G (arm n) (t i + s) + D
  rw [he, shifted, show D = ∫ _ : Ω, D ∂ρ by simp, ← integral_add hraw (integrable_const D)]
  apply integral_mono_ae hg (hraw.add (integrable_const D))
  filter_upwards [hxy] with w hw
  have hget (u : ℝ) (hu : |u| ≤ R) :
      H.padded P n (s + u) ≤ L (arm n) (t i + s + u) - X (t i + s + u) + (|H.loss 0| + 1) := by
    have hx := hi (s + u) ⟨by linarith only [hs.1, (abs_le.mp hu).1],
      add_le_add hs.2 (abs_le.mp hu).2⟩
    rw [Real.dist_eq, hlat, sample_spacing, ← add_assoc] at hx
    unfold padded
    linarith only [(abs_lt.mp hx).2]
  simp only [Pi.add_apply, D]
  linarith only [hget (x w) hw.1, hget (y w) hw.2, H.padded_nonneg hν hS hp hP n (s + y w)]

end Secant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
