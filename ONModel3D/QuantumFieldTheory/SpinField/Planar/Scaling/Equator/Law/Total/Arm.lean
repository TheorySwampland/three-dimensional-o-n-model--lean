module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Transfer

/-! A comparison with the positive part of a single arm. The error
retains the full decay of the secant loss, plus a freely chosen mesh
tolerance. The second arm requires no independent measurability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set Critical NonGaussian Orbit Potential
open Selection.Speed (spacing)
open Equator.Window (arm arm_tendsto)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ} {t : ℕ → ℝ}
  {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R : ℝ}

def positive (H : Secant ν S p δ) (P : FieldLaw 2) (n : ℕ) (s : ℝ) : ℝ :=
  max (H.field n (timeAct p s P)) 0

theorem continuous_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ) (hP : P ∈ clusterLaws ν S p) (n : ℕ) :
    Continuous (positive H P n) :=
  ((H.continuous_field hν hS hp n).comp_continuous (continuous_timeAct hν hS hp hP)
    (timeAct_mem hν hS hp hP)).max continuous_const

theorem average_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (hlat : H.lattice = sample L X) (hx : Measurable x)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (a b : ℝ)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
      shifted ρ x (positive H P n) s ≤ G (arm n) (t i + s) + 2 * (|H.loss n| + e n) := by
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, hv, hl⟩
  filter_upwards [arm_tendsto.eventually ha] with n hn
  have hu := H.uniform hν hS hp ht hl n (isCompact_Icc (a := a - R) (b := b + R))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (he n),
    (tendsto_atTop_add_const_right atTop a ht).eventually_ge_atTop T] with i hi htime s hs
  obtain ⟨hraw, hread⟩ := hT (t i + s) (htime.trans (add_le_add le_rfl hs.1))
  have hbound (u : ℝ) (hu : |u| ≤ R) :
      positive H P n (s + u) ≤ L (arm n) (t i + s + u) - X (t i + s + u) +
        (|H.loss n| + e n) := by
    have hclose := hi (s + u) ⟨by linarith only [hs.1, (abs_le.mp hu).1],
      add_le_add hs.2 (abs_le.mp hu).2⟩
    rw [Real.dist_eq, hlat, sample_spacing, ← add_assoc] at hclose
    have hlower := H.bound (timeAct_mem hν hS hp hP (s + u)) n
    exact max_le (by linarith only [(abs_lt.mp hclose).2, abs_nonneg (H.loss n)])
      (by linarith only [(abs_lt.mp hclose).2, hlower, le_abs_self (H.loss n)])
  have hg := shifted_integrable hx (hxy.mono fun _ h => h.1) (continuous_positive hν hS hp H hP n) s
  let A := 2 * (|H.loss n| + e n)
  change _ ≤ G (arm n) (t i + s) + A
  rw [hread, shifted, show A = ∫ _ : Ω, A ∂ρ by simp, ← integral_add hraw (integrable_const A)]
  apply integral_mono_ae hg (hraw.add (integrable_const A))
  filter_upwards [hxy] with w hw
  have hy : 0 ≤ positive H P n (s + y w) := le_max_right _ _
  simp only [Pi.add_apply, A]
  linarith only [hbound (x w) hw.1, hbound (y w) hw.2, hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
end
