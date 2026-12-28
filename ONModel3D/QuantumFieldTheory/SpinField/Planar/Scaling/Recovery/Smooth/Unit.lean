module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Definition

/-!
# Magnetic units in a reflected cube

Any nonzero full weak limit fixes the multiplier with respect to a
single nonzero probe. Comparison with the box normalization then
bounds both the physical site weight and the coefficient used for
magnetic polynomials on a larger box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical Scaling NonGaussian Filter MeasureTheory
open Stress.Fixed.Construction.Displacement
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2}

/-- The scale relative to a nonzero real probe converges without
assuming moment convergence in the original lattice unit. -/
theorem probe_factor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) {p : RealTest} (hp : p ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun a => (z a).val * probeNorm ν S p a) atBot (𝓝 d) := by
  obtain ⟨ρ,hρ,_,hv⟩ := full_probe_limit hν hS hp ⟨z,μ,h,hμ⟩
  have hm (a : ℕ → Spacing) (ha : Tendsto a atTop atBot) :=
    ratio_on_mesh hS (probe_pos hν hS hp) (tendsto_spacing_zero.comp ha)
      (w := z) (h.comp ha) hμ (hρ.1.comp ha) hv
  obtain ⟨a,ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  obtain ⟨c,_,hc⟩ := hm a ha
  refine ⟨c.val,c.property,tendsto_iff_seq_tendsto.mpr fun b hb => ?_⟩
  obtain ⟨d,hd,he⟩ := hm b hb
  rw [(he c).mp ((hc c).mpr rfl)]
  exact hd

theorem unit_bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ a : Spacing in atBot,
      a.val ^ 3 * (z a).val ≤ A * Critical.amplitude ν (meshRadius a) ∧
      Critical.amplitude ν (meshRadius a) ≤ B * a.val ^ 3 * (z a).val := by
  let hg := (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  let u := varianceUnit ν hg
  obtain ⟨d,hd,ht⟩ := probe_factor hν hS h hμ plateau_ne_zero
  obtain ⟨L,U,hL,hU,hu⟩ := probe_comparable hν hS plateau_ne_zero
  refine ⟨(d+1)/L,U/(d/2),by positivity,by positivity,?_⟩
  filter_upwards [hu,ht.eventually_const_le (half_lt_self hd),
    ht.eventually_le_const (lt_add_one d)] with a h₀ h₁ h₂
  have hZ := (z a).property
  have hV := (u a).property
  have h₃ : (z a).val ≤ (d+1)/L * (u a).val := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    refine (mul_le_mul_of_nonneg_left h₀.1 hZ.le).trans ?_
    rw [mul_left_comm, mul_comm (d+1)]
    exact mul_le_mul_of_nonneg_left h₂ hV.le
  have h₄ : (u a).val ≤ U/(d/2) * (z a).val := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hd)]
    refine (mul_le_mul_of_nonneg_left h₁ hV.le).trans ?_
    rw [mul_left_comm, mul_comm U]
    exact mul_le_mul_of_nonneg_left h₀.2 hZ.le
  rw [← cell_volume_mul_unit hg]
  have ha := pow_pos a.property 3
  constructor
  · simpa only [mul_left_comm (a.val^3) ((d+1)/L)] using mul_le_mul_of_nonneg_left h₃ ha.le
  · simpa only [mul_left_comm (a.val^3) (U/(d/2)),mul_assoc] using
      mul_le_mul_of_nonneg_left h₄ ha.le

theorem fold_lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a : Spacing in atBot,
      1 / Fold.scale ν (3 * (4 * ⌈a.val⁻¹⌉₊)) ≤
        B * a.val ^ 3 * (z a).val := by
  obtain ⟨_,B,_,hB,hu⟩ := unit_bounds hν hS h hμ
  refine ⟨B,hB,?_⟩
  filter_upwards [hu,tendsto_spacing_zero.eventually_le_const zero_lt_one] with a ha h₁
  have hr : meshRadius a ≤ 3 * (4 * ⌈a.val⁻¹⌉₊) := by
    rw [meshRadius_eq_floor h₁]
    have := Nat.floor_le_ceil (a.val⁻¹)
    omega
  have hg := (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  refine le_trans ?_ ha.2
  rw [one_div, Critical.amplitude]
  apply inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr (meshRadius_pos a)) _)
    (susceptibility_pos hg _)))
  exact Real.sqrt_le_sqrt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hr) 3) (susceptibility_mono hg (hr.trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)))) (susceptibility_pos hg _).le (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
