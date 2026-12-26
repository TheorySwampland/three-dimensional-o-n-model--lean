module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Eigenspace

/-! The modulus of a wave gives a real majorant for its transfer. Strict
positivity of the kernel and full support make this majorant positive everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

/-- Complex wave obtained by taking the absolute value pointwise. -/
def magnitude (f : Wave N L) : Wave N L :=
  ⟨fun s => (‖f s‖ : ℂ), Complex.continuous_ofReal.comp f.continuous.norm⟩

theorem magnitude_apply (f : Wave N L) (s : Layer N L) : magnitude f s = (‖f s‖ : ℂ) := rfl

theorem norm_magnitude (f : Wave N L) (s : Layer N L) : ‖magnitude f s‖ = ‖f s‖ := by
  simp [magnitude_apply]

theorem norm_lift_magnitude (f : Wave N L) : ‖lift (magnitude f)‖ = ‖lift f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_lift_sq, norm_lift_sq]
  simp only [norm_magnitude]

def major (β : ℝ) (f : Wave N L) (s : Layer N L) :=
  ∫ t, kernel β s t * ‖f t‖ ∂law N L

theorem major_pos (β : ℝ) {f : Wave N L} (hf : f ≠ 0) (s : Layer N L) :
    0 < major β f s := by
  have := full N L
  have hc : Continuous (fun t => kernel β s t * ‖f t‖) :=
    ((continuous_kernel β).comp (Continuous.prodMk_right s)).mul f.continuous.norm
  obtain ⟨t,ht⟩ := not_forall.mp (mt ContinuousMap.ext hf)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := t) hc
    (Charge.integrable_of_continuous _ hc) (fun u => mul_nonneg (kernel_pos β s u).le
      (norm_nonneg _)) ?_
  exact mul_ne_zero (kernel_pos β s t).ne' (norm_ne_zero_iff.mpr ht)

theorem B_magnitude (β : ℝ) (f : Wave N L) (s : Layer N L) :
    B N L β (magnitude f) s = (major β f s : ℂ) := by
  rw [B_apply, major, ← integral_complex_ofReal]
  simp only [magnitude_apply, Complex.ofReal_mul]

theorem norm_B_le (β : ℝ) (f : Wave N L) (s : Layer N L) :
    ‖B N L β f s‖ ≤ major β f s := by
  rw [B_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun t => by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos β s t)])

theorem norm_B_magnitude (β : ℝ) (f : Wave N L) (s : Layer N L) :
    ‖B N L β (magnitude f) s‖ = major β f s := by
  rw [B_magnitude, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((norm_nonneg _).trans (norm_B_le β f s))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
