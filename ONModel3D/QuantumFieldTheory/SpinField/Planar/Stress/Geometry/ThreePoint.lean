module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Readout

/-! The scalar dilation measurement in each real component of the XY
field determines every entry of the stress three-point coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open Filter MeasureTheory
open StressTensor.Charge (insertion response exists_window dilated_support outer_support)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {μ : FieldLaw 2} {T : Insertion}

/-- A local dilation acts on one of two separated magnetic probes. The
zero off-diagonal coefficient follows from the same computation as the
diagonal Ward coefficient. -/
theorem polarizedAmplitude_eq (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) (hi : IsStressInsertion G Δ B T)
    (hw : Ward μ Δ T) (hu : UnitCovariance μ Δ) (i j : Fin 2) :
    polarizedAmplitude Δ hg i j = if i = j then -(3 * Δ) / (8 * Real.pi) else 0 := by
  obtain ⟨χ, f, F, w⟩ := exists_window Δ
  obtain ⟨hint, hlim⟩ := w.insertion_limit (polarizedAmplitude Δ hg i j)
  have he : (fun t => ∫ p, insertion Δ (polarizedAmplitude Δ hg i j) χ f t p) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => (if i = j then (1 : ℝ) else 0) * ∫ q, response Δ f F t q := by
    filter_upwards [self_mem_nhdsWithin, w.tests, w.separated, hint] with t ht htest hd hit
    change 0 < t at ht
    obtain ⟨a, b, v, H, ρ, hv, _, hH, hρ, hχ, hx, hy, hF, hb⟩ := htest
    have hab := StressTensor.Charge.compact_pair
      (dilated_support (sq_pos_of_pos ht) hx w.compact).1
      (outer_support (sq_pos_of_pos ht) hy w.compact).1
    rw [Geometry.Probe.insertion_eq hp hg hi i j w ht hd hit hx hy hH hχ,
      Geometry.Probe.ward_pair hi hw i j hab hv hH hρ hb,
      Geometry.Probe.response_eq hu i j hF hy]
  have h := tendsto_nhds_unique (hlim.congr' he)
    (w.response_limit.const_mul (if i = j then (1 : ℝ) else 0))
  by_cases hij : i = j
  · rw [ite_eq_left hij, one_mul] at h
    rw [ite_eq_left hij]
    apply (eq_div_iff (by positivity : 8 * Real.pi ≠ 0)).mpr
    linarith
  · rw [ite_eq_right hij, zero_mul] at h
    rw [ite_eq_right hij]
    exact (mul_eq_zero.mp (mul_eq_zero.mp h |>.resolve_right
      (by exact neg_ne_zero.mpr (by positivity)))).resolve_right (by norm_num)

/-- The Ward coefficient is determined before the conservation condition
has been proved on the mixed kernel. -/
theorem threePoint_of_polarized_ward (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G)
    (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T) (hu : UnitCovariance μ Δ) :
    HasStressThreePoint G Δ :=
  threePoint_of_polarizedAmplitude hp hg (polarizedAmplitude_eq hp hg hi hw hu)

theorem threePointAmplitude_eq (hc : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (hw : Ward μ Δ T) (hu : UnitCovariance μ Δ) (i j : Fin 2) :
    threePointAmplitude hc i j = if i = j then -(3 * Δ) / (8 * Real.pi) else 0 :=
  polarizedAmplitude_eq hc.primary (isPolarized_of_conserved hc.stress) hi hw hu i j

/-- Unit covariance and the one-stress Ward identity force the complete
three-point formula for all ordered color pairs and all polarizations. -/
theorem threePoint_of_ward (hc : G.IsConformal (fun _ => Δ)) (hi : IsStressInsertion G Δ B T)
    (hw : Ward μ Δ T) (hu : UnitCovariance μ Δ) : HasStressThreePoint G Δ :=
  threePoint_of_amplitude hc (threePointAmplitude_eq hc hi hw hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
