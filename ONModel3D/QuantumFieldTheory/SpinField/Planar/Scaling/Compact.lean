module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Pass from the box unit to an arbitrary nonzero real Schwartz probe.
The old unit multiplies the raw field, including its cell volume, and
the scalar comparison uses a second moment on the same subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem nondegenerate_map_smul (hn : IsNondegenerate μ) {c : ℝ} (hc : 0 < c) :
    IsNondegenerate (μ.map (fun ω => c • ω)) := by
  constructor
  · intro f
    rw [ProbabilityMeasure.toMeasure_map, integral_map
      (continuous_const_smul c).measurable.aemeasurable
      (continuous_eval_const f).aestronglyMeasurable]
    simp only [smul_apply, smul_eq_mul, integral_const_mul, hn.1, mul_zero]
  · intro i f hf
    rw [second_map_smul]
    exact mul_pos (sq_pos_of_pos hc) (hn.2 i f hf)

theorem law_ne_zero_of_second {f : SpinTest 2}
    (hv : (∫ ω, (ω f) ^ 2 ∂μ.toMeasure) = 1) :
    μ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
  intro h
  rw [h, integral_dirac] at hv
  simp at hv

/-- The second moment in any given unit determines its ratio to the probe
unit. This applies to a signed test, independently of its integral. -/
theorem tendsto_probe_factor (hS : IsRawField S) {z : Spacing → Spacing}
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ) (p : RealTest) :
    Tendsto (fun j => (z (a j)).val * probeNorm ν S p (a j)) atTop
      (𝓝 (Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure))) := by
  have ht := (hl.2 2 (fun _ => componentTest 0 p)).2.2
  simp only [mixedMoment, Fin.prod_const] at ht
  exact ht.sqrt.congr fun j => by
    rw [second_law ν hS]
    exact Real.sqrt_sq (mul_nonneg (z (a j)).property.le (Real.sqrt_nonneg _))

/-- The box-normalized field has a joint limit on a subsequence of each
vanishing mesh. Its limiting standard deviation is strictly positive. -/
private theorem box_extract (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a) :
    let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
    ∃ (k : ℕ → ℕ) (ρ : FieldLaw 2) (d : ℝ), StrictMono k ∧
      HasFieldLimit atTop (fun j => law ν S z (a (k j))) ρ ∧ IsNondegenerate ρ ∧
      0 < d ∧ Tendsto (fun j => (z (a (k j))).val * probeNorm ν S p (a (k j))) atTop (𝓝 d) := by
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k, ρ, M, W, hk, _, _, hl⟩ := hi.arbitrary_mesh hF a ha
  have h : HasFieldLimit atTop (fun j => law ν S z ((a ∘ k) j)) ρ := hl.convergence
  exact ⟨k, ρ, _, hk, h, hl.nondegenerate, Real.sqrt_pos.mpr (hl.nondegenerate.2 0 p hp),
    tendsto_probe_factor hS h p⟩

/-- The box and probe units are comparable at every sufficiently fine
spacing. A sequence escaping all positive compact intervals contradicts
the positive, finite subsequential standard deviation. -/
theorem probe_comparable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ a in (atBot : Filter Spacing),
      L ≤ (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val *
        probeNorm ν S p a ∧
      (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val *
        probeNorm ν S p a ≤ U := by
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  let b := fun a => (z a).val * probeNorm ν S p a
  obtain ⟨s, hs⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  have hz : Vanishing s := tendsto_spacing_zero.comp hs
  by_contra h
  have bad (n : ℕ) : ∃ a : Spacing, a ≤ s n ∧ ¬ ((s n).val ≤ b a ∧ b a ≤ (s n).val⁻¹) := by
    by_contra! hall
    exact h ⟨_, _, (s n).property, inv_pos.mpr (s n).property, eventually_atBot.mpr ⟨_, hall⟩⟩
  choose a ha hbad using bad
  have hv : Vanishing a := squeeze_zero (fun n => (a n).property.le) ha hz
  obtain ⟨k, ρ, d, hk, _, _, hd, ht⟩ := box_extract hν hS hp hv
  have hsk := hz.subseq hk
  have hu : Tendsto (fun j => b (a (k j)) * (s (k j)).val) atTop (𝓝 0) := by
    simpa only [b, z, Function.comp_apply, mul_zero] using ht.mul hsk
  obtain ⟨j, hj, hj'⟩ := ((Tendsto.eventually_lt hsk ht hd).and
    (hu.eventually_lt_const zero_lt_one)).exists
  exact hbad (k j) ⟨hj.le, by
    rw [← one_div]
    exact (le_div_iff₀ (s (k j)).property).mpr hj'.le⟩

theorem probe_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∀ᶠ a in atBot, 0 < probeNorm ν S p a := by
  obtain ⟨_, _, hL, _, h⟩ := probe_comparable hν hS hp
  filter_upwards [h] with a ha
  exact pos_of_mul_pos_right (hL.trans_le ha.1)
    (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).property.le

/-- The same map of indices gives weak convergence and all the mixed
moments. The ratio used on a coarse prefix need not be the inverse norm. -/
theorem probe_extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw 2), StrictMono k ∧
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a (k j))) μ ∧
      IsNondegenerate μ ∧ (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1 := by
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  obtain ⟨k, ρ, d, hk, hl, hn, hd, ht⟩ := box_extract hν hS hp ha
  have hb := (Ratio.tendsto_atBot_of_vanishing (ha.subseq hk)).eventually (probe_pos hν hS hp)
  let u := probeUnit ν S p
  have hr : Tendsto (fun j => (u (a (k j))).val / (z (a (k j))).val) atTop (𝓝 d⁻¹) := by
    refine (ht.inv₀ hd.ne').congr' ?_
    filter_upwards [hb] with j hj
    simp only [Function.comp_apply] at hj
    simp only [u, z, probeUnit, dite_eq_left hj, div_eq_mul_inv, mul_inv_rev]
  let μ := ρ.map (fun ω => d⁻¹ • ω)
  have hc : HasFieldLimit atTop (fun j => law ν S u (a (k j))) μ := by
    have he : (fun j => law ν S u (a (k j))) =
        (fun j => (law ν S z (a (k j))).map
          (fun ω => ((u (a (k j))).val / (z (a (k j))).val) • ω)) :=
      funext fun j => law_change ν hS z u (a (k j))
    rw [he]
    exact fieldLimit_map_smul hl hr
  refine ⟨k, μ, hk, hc, nondegenerate_map_smul hn (inv_pos.mpr hd), ?_⟩
  have hv := (hc.2 2 (fun _ => componentTest 0 p)).2.2
  simp only [mixedMoment, Fin.prod_const] at hv
  refine tendsto_nhds_unique hv (tendsto_const_nhds.congr' ?_)
  filter_upwards [hb] with j hj
  simp only [Function.comp_apply] at hj
  rw [second_law ν hS]
  simp only [u, probeUnit, dite_eq_left hj, inv_mul_cancel₀ hj.ne', one_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
