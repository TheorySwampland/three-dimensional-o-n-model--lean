module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Uniform

/-! Transfer from the raw lattice secants on one realization of each
cluster law. A cofinal subfamily of the mesh indices can depend on
both the time horizon and the secant. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set
open scoped Topology

theorem window_le {T B : ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hg : Continuous g) (ht : TendstoUniformlyOn f g atTop (Icc 0 T))
    (hb : ∃ᶠ j in atTop, IntegrableOn (f j) (Ioc 0 T) ∧ ∫ u in Ioc 0 T, f j u ≤ B) :
    ∫ u in Ioc 0 T, g u ≤ B := by
  let ρ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hi : Integrable g ρ := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨ε, _, hε, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hlim : Tendsto (fun n => B + ρ.real univ * ε n) atTop (𝓝 B) := by
    simpa only [mul_zero, add_zero] using (hz.const_mul (ρ.real univ)).const_add B
  apply ge_of_tendsto' hlim
  intro n
  obtain ⟨j, ⟨hf, hj⟩, hu⟩ := (hb.and_eventually
    (Metric.tendstoUniformlyOn_iff.mp ht _ (hε n))).exists
  have hfi : Integrable (f j) ρ := hf
  have hle : ∀ᵐ u ∂ρ, g u ≤ f j u + ε n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hmem
    have h₀ := hu u (Ioc_subset_Icc_self hmem)
    rw [Real.dist_eq] at h₀
    linarith only [(abs_lt.mp h₀).1, (abs_lt.mp h₀).2]
  refine (integral_mono_ae hi (hfi.add (integrable_const (ε n))) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hfi (integrable_const _), integral_const, smul_eq_mul]
  exact add_le_add hj le_rfl

open Critical NonGaussian Potential Orbit
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ}

/-- One realizing sequence per field and one bound per sequence. -/
def LatticeBound (H : Secant ν S p δ) : Prop :=
  ∀ μ ∈ clusterLaws ν S p, ∃ (t : ℕ → ℝ) (B : ℝ), Tendsto t atTop atTop ∧
    Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 μ) ∧
    ∀ N : ℕ, ∃ᶠ n in atTop, ∃ᶠ j in atTop,
      IntegrableOn (fun u => H.lattice n (spacing (t j + u))) (Ioc (0 : ℝ) N) ∧
      (∫ u in Ioc (0 : ℝ) N, H.lattice n (spacing (t j + u))) ≤ B

theorem probe_lattice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (H : Secant ν S p δ) (hb : LatticeBound H) :
    let m := potential (timeAct p) (slope H.field)
    Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  refine probe_secant hν hS hp H fun μ hμ => ?_
  obtain ⟨t, B, ht, hY, h⟩ := hb μ hμ
  refine ⟨B, fun N => (h N).mono fun n hn => ?_⟩
  have hc := (H.continuous_field hν hS hp n).comp_continuous
    (continuous_timeAct hν hS hp hμ) (timeAct_mem hν hS hp hμ)
  exact window_le hc (H.uniform hν hS hp ht hY n isCompact_Icc) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
