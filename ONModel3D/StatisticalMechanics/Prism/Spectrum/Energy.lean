module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuous functions on the normalized spectral interval in
prism/layer.md, lines 43–59, and sampling.md, lines 18–30. The
weighted energy extends continuously from the polynomial tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory

abbrev E := C(Set.Icc (0 : ℝ) 1, ℝ)

def poly : Polynomial ℝ →ₗ[ℝ] E :=
  (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)).toLinearMap

theorem poly_apply (p : Polynomial ℝ) (t : Set.Icc (0 : ℝ) 1) :
    poly p t = p.eval (t : ℝ) := rfl

theorem denseRange_poly : DenseRange poly := by
  refine Metric.denseRange_iff.mpr fun f ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
  exact ⟨p, by rw [dist_comm, dist_eq_norm]; exact hp⟩

variable (μ : Measure (Set.Icc (0 : ℝ) 1))

def energy (f : E) : ℝ := ∫ t, (t : ℝ) * (f t)^2 ∂μ

theorem energy_nonneg (f : E) : 0 ≤ energy μ f :=
  integral_nonneg fun t => mul_nonneg t.property.1 (sq_nonneg _)

variable [IsFiniteMeasure μ]

theorem continuous_energy : Continuous (energy μ) := by
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun (f : E) (t : Set.Icc (0 : ℝ) 1) => (t : ℝ) * (f t)^2)
    (μ := μ) isCompact_univ ?_ (fun _ x _ hx => (hx (Set.mem_univ x)).elim))
  exact ((continuous_subtypeVal.comp continuous_snd).mul
    ((continuous_fst.eval continuous_snd).pow 2)).continuousOn

theorem energy_le (f : E) : energy μ f ≤ μ.real Set.univ * ‖f‖^2 := by
  have hi : Integrable (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) * (f t)^2) μ :=
    (continuous_subtypeVal.mul (f.continuous.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (integral_mono hi (integrable_const (‖f‖^2)) fun t => ?_).trans_eq ?_
  · refine (mul_le_of_le_one_left (sq_nonneg _) t.property.2).trans ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) 2
  · rw [integral_const, smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
end
