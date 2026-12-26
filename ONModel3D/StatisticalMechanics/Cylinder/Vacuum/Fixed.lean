module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Pull

/-! The integral of a positive vacuum wave is nonzero, fixing the scalar
by which a symmetry could act on the one-dimensional eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

theorem integral_ne_zero {f : Wave N L} (hp : ∀ s, 0 < (f s).re ∧ (f s).im = 0) :
    (∫ s, f s ∂law N L) ≠ 0 := by
  have := full N L
  obtain ⟨s⟩ := nonempty N L
  have hr : Continuous (fun x => (f x).re) := Complex.continuous_re.comp f.continuous
  have h := integral_pos_of_integrable_nonneg_ne_zero (μ := law N L) (x := s) hr
    (Charge.integrable_of_continuous _ hr) (fun x => (hp x).1.le) (hp s).1.ne'
  have he : (∫ s, f s ∂law N L) = ((∫ s, (f s).re ∂law N L : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => Complex.ext rfl (hp x).2)
  rw [he]
  exact Complex.ofReal_ne_zero.mpr h.ne'

variable (u : Layer N L ≃ₜ Layer N L)

theorem fixed_positive (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (h : IsVacuumValue N L β r)
    {f : Wave N L} (hp : ∀ s, 0 < (f s).re ∧ (f s).im = 0)
    (he : IsEigenfunction β r f) : pull u f = f := by
  obtain ⟨c,hc⟩ := proportional h (wave_ne_zero hp) he (pull_eigen u hu hk he)
  have hi : (∫ s, pull u f s ∂law N L) = ∫ s, f s ∂law N L :=
    hu.integral_comp u.measurableEmbedding f
  rw [hc] at hi
  simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] at hi
  have hc' : c = 1 := mul_right_cancel₀ (integral_ne_zero hp) (hi.trans (one_mul _).symm)
  rw [hc, hc', one_smul]

theorem fixed (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (h : IsVacuumValue N L β r)
    {f : Wave N L} (he : IsEigenfunction β r f) : pull u f = f := by
  obtain ⟨g,hp,hg⟩ := positive h
  obtain ⟨c,rfl⟩ := proportional h (wave_ne_zero hp) hg he
  change pullMap u (c • g) = _
  rw [map_smul, pullMap_apply, fixed_positive u hu hk h hp hg]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
