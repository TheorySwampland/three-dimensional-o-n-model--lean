module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol

/-! Restriction of a lattice kernel to a coordinate plane integrates its
symbol over the momentum normal to the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped Topology

variable {d : ℕ} {K : (Fin (d+1) → ℤ) → ℝ} {F : (Fin (d+1) → ℝ) → ℂ}

theorem wave_cons (x : Fin d → ℤ) (t : ℝ) (p : Fin d → ℝ) :
    wave (Fin.cons 0 x : Fin (d+1) → ℤ) (Fin.cons t p : Fin (d+1) → ℝ) = wave x p := by
  simp [wave,Fin.sum_univ_succ]

theorem mem_cube_cons {t : ℝ} {p : Fin d → ℝ} :
    (Fin.cons t p : Fin (d+1) → ℝ) ∈ cube (d+1) ↔
      t ∈ Set.Icc (-Real.pi) Real.pi ∧ p ∈ cube d := by
  simp only [cube,Set.mem_Icc,Pi.le_def,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  tauto

/-- Fubini on the cube with the first coordinate integrated inside. -/
theorem slice_integral {G : (Fin (d+1) → ℝ) → ℂ} (hG : IntegrableOn G (cube (d+1))) :
    IntegrableOn (fun p => ∫ t in Set.Icc (-Real.pi) Real.pi, G (Fin.cons t p)) (cube d) ∧
      (∫ k in cube (d+1), G k) =
        ∫ p in cube d, ∫ t in Set.Icc (-Real.pi) Real.pi, G (Fin.cons t p) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm _
  have ha (z : ℝ × (Fin d → ℝ)) : e z = Fin.cons z.1 z.2 := Fin.insertNth_zero' _ _
  have hs : e ⁻¹' cube (d+1) = Set.Icc (-Real.pi) Real.pi ×ˢ cube d := by
    ext ⟨t,p⟩
    rw [Set.mem_preimage,ha]
    exact mem_cube_cons
  have hm := he.restrict_preimage_emb e.measurableEmbedding (cube (d+1))
  rw [hs,Measure.volume_eq_prod,← Measure.prod_restrict] at hm
  have hi : Integrable (fun z : ℝ × (Fin d → ℝ) => G (Fin.cons z.1 z.2))
      ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod (volume.restrict (cube d))) := by
    simpa only [Function.comp_def,ha] using
      (hm.integrable_comp_emb e.measurableEmbedding).mpr hG
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← hm.integral_comp e.measurableEmbedding]
  simp only [ha]
  exact integral_prod_symm _ hi

/-- The symbol on the plane is the normal average of the symbol in space. -/
theorem Reads.slice (h : Reads K F) :
    Reads (fun x : Fin d → ℤ => K (Fin.cons 0 x))
      (fun p => (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in Set.Icc (-Real.pi) Real.pi, F (Fin.cons t p)) where
  integrable := Integrable.const_mul (slice_integral h.integrable).1 _
  value x := by
    have hp : 2 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hv := h.value (Fin.cons 0 x)
    rw [(slice_integral (integrable_wave h.integrable _)).2] at hv
    simp only [wave_cons,integral_const_mul] at hv
    simp only [mul_left_comm _ (2 * (Real.pi : ℂ))⁻¹]
    rw [integral_const_mul,hv,pow_succ,mul_comm (_ ^ d),mul_assoc,inv_mul_cancel_left₀ hp]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
