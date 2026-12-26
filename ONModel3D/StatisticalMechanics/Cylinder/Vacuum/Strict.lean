module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Norm

/-! Pointwise domination and equality in the Hilbert norm force every
extremal wave to have a strictly positive modulus which is itself an eigenfunction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

theorem norm_eq_of_le {f g : Wave N L} (h : ∀ s, ‖f s‖ ≤ ‖g s‖)
    (h' : ‖lift g‖ ≤ ‖lift f‖) (s : Layer N L) : ‖f s‖ = ‖g s‖ := by
  have := full N L
  have hf : Continuous (fun t => ‖f t‖^2) := f.continuous.norm.pow 2
  have hg : Continuous (fun t => ‖g t‖^2) := g.continuous.norm.pow 2
  by_contra hn
  have hp := integral_pos_of_integrable_nonneg_ne_zero (μ := law N L) (x := s)
    (hg.sub hf) (Charge.integrable_of_continuous _ (hg.sub hf))
    (fun t => sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h t) _))
    (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((h s).lt_of_ne hn))).ne'
  simp only [Pi.sub_apply] at hp
  rw [integral_sub (Charge.integrable_of_continuous _ hg) (Charge.integrable_of_continuous _ hf),
    ← norm_lift_sq, ← norm_lift_sq] at hp
  exact hp.not_ge (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h' _))

variable {z : ℂ} {f : Wave N L}

theorem major_eq (hz : ‖z‖ = ‖T N L β‖) (he : B N L β f = z • f) (s : Layer N L) :
    major β f s = ‖T N L β‖ * ‖f s‖ := by
  have h₁ (t : Layer N L) : ‖B N L β f t‖ ≤ ‖B N L β (magnitude f) t‖ := by
    rw [norm_B_magnitude]
    exact norm_B_le _ _ _
  have h₂ : ‖lift (B N L β (magnitude f))‖ ≤ ‖lift (B N L β f)‖ := by
    rw [← T_lift, he, map_smul, norm_smul, hz, ← norm_lift_magnitude f]
    exact (T N L β).le_opNorm _
  rw [← norm_B_magnitude, ← norm_eq_of_le h₁ h₂ s, he, ContinuousMap.smul_apply,
    norm_smul, hz]

theorem nonvanishing (hz : ‖z‖ = ‖T N L β‖) (he : B N L β f = z • f) (hf : f ≠ 0)
    (s : Layer N L) : f s ≠ 0 := by
  have hp := major_pos β hf s
  rw [major_eq hz he] at hp
  intro h
  simp [h] at hp

theorem magnitude_eigen (hz : ‖z‖ = ‖T N L β‖) (he : B N L β f = z • f) :
    IsEigenfunction β ‖T N L β‖ (magnitude f) := by
  apply eigen_iff.mpr
  ext s : 1
  rw [B_magnitude, major_eq hz he, Complex.ofReal_mul, ContinuousMap.smul_apply, magnitude_apply]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
