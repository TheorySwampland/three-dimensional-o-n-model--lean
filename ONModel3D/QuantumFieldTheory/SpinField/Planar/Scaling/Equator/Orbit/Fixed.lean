module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import UniqueCFT.Analysis.Multiplicative

/-! Scaling at one fixed cluster law. Measurability of its positive character
comes from ratios along a single realizing sequence of lattice spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

private def exponential (t : ℝ) : Spacing := ⟨Real.exp t, Real.exp_pos t⟩

private theorem measurable_gain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    Measurable (fun t => gain p (exponential t) μ) := by
  obtain ⟨a, ha, hl⟩ := hμ
  let Z (j : ℕ) (t : ℝ) :=
    probeNorm ν S p (Dilation.mesh (exponential t) (a j)) / probeNorm ν S p (a j)
  have hc (j : ℕ) : Measurable (Z j) := by
    have hm : Continuous (fun t : ℝ => Dilation.mesh (exponential t) (a j)) :=
      (Real.continuous_exp.mul continuous_const).subtype_mk _
    exact (((continuous_probeNorm ν hS p).comp hm).div_const _).measurable
  exact measurable_of_tendsto_metrizable hc (tendsto_pi_nhds.mpr fun t =>
    (fixed_mesh hν hS hp ha hl (exponential t)).2)

/-- A single fixed law determines a power ratio on its own realizing
sequences. The exponent is allowed to depend on that law. -/
theorem power_of_act_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (h : ∀ r, act p r μ = μ) :
    ∃ Δ : ℝ, ∀ r : Spacing, gain p r μ = r.val ^ Δ := by
  have hn := (cluster_unit hν hS hp hμ).1
  have hmul (s t : ℝ) : gain p (exponential (s + t)) μ =
      gain p (exponential s) μ * gain p (exponential t) μ := by
    have he : exponential (s + t) = Dilation.mesh (exponential s) (exponential t) :=
      Subtype.ext (Real.exp_add s t)
    rw [he, gain_mul hν hS hp hμ, h]
  obtain ⟨Δ, hΔ⟩ := UniqueCFT.exists_exp_of_measurable_mul _
    (measurable_gain hν hS hp hμ) (fun t => gain_pos hp hn (exponential t)) hmul
  refine ⟨Δ, fun r => ?_⟩
  have he : exponential (Real.log r.val) = r := Subtype.ext (Real.exp_log r.property)
  rw [Real.rpow_def_of_pos r.property, ← hΔ, he]

private theorem exponent (r : Spacing) (Δ : ℝ) :
    r.val ^ (Δ - 3) = r.val ^ Δ / r.val ^ 3 := by
  rw [Real.rpow_sub r.property, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]

theorem gain_eq_rpow (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales μ Δ) (r : Spacing) :
    gain p r μ = r.val ^ Δ := by
  have he : pullLaw r μ = μ.map (fun ω => r.val ^ (Δ - 3) • ω) := hd r
  rw [gain, he, deviation_map_smul p μ (Real.rpow_nonneg r.property.le _),
    deviation_eq_one hν hS hp hμ, mul_one, exponent, mul_div_cancel₀ _ (pow_ne_zero 3 r.property.ne')]

theorem act_eq_of_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales μ Δ) (r : Spacing) :
    act p r μ = μ := by
  have he : pullLaw r μ = μ.map (fun ω => r.val ^ (Δ - 3) • ω) := hd r
  rw [act, he]
  exact normalize_map_smul (deviation_eq_one hν hS hp hμ) (Real.rpow_pos_of_pos r.property _)

theorem scales_of_act_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (h : ∀ r, act p r μ = μ) :
    ∃ Δ : ℝ, Scales μ Δ := by
  obtain ⟨Δ, hΔ⟩ := power_of_act_eq hν hS hp hμ h
  refine ⟨Δ, fun r => ?_⟩
  change pullLaw r μ = μ.map (fun ω => r.val ^ (Δ - 3) • ω)
  have he : deviation p (pullLaw r μ) = r.val ^ (Δ - 3) := by
    rw [exponent, ← hΔ, gain, mul_div_cancel_left₀ _ (pow_ne_zero 3 r.property.ne')]
  have hm := map_normalize (deviation_pull_pos hp (cluster_unit hν hS hp hμ).1 r)
  rw [show normalize p (pullLaw r μ) = μ from h r, he] at hm
  exact hm.symm

theorem scales_of_timeAct_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (h : ∀ t, timeAct p t μ = μ) :
    ∃ Δ : ℝ, Scales μ Δ := by
  apply scales_of_act_eq hν hS hp hμ
  intro r
  simpa only [timeAct, Selection.Speed.spacing_neg_log] using h (-Real.log r.val)

theorem fixed_iff_scales (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    (∀ t, timeAct p t μ = μ) ↔ ∃ Δ : ℝ, Scales μ Δ :=
  ⟨scales_of_timeAct_eq hν hS hp hμ,
    fun ⟨_, hd⟩ t => act_eq_of_scales hν hS hp hμ hd (Selection.Speed.spacing t)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
