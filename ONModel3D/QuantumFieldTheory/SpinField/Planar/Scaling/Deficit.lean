module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal

/-! The same change of unit multiplies the Euclidean fourth cumulant,
its norm product and the truncated Wightman four-point function by the
fourth power. The convergence of the deficit uses the full mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical NonGaussian Filter MeasureTheory QFTInfra.WightmanAxiom

private theorem wickSum_scale {K : Type*} [CommSemiring K] (c : K) (C : Fin 4 → Fin 4 → K) :
    wickSum (fun i j => c ^ 2 * C i j) = c ^ 4 * wickSum C := by
  unfold wickSum
  ring

theorem fourthCumulant_map_smul (ρ : FieldLaw 2) (c : ℝ) (e : SpinSpace 2)
    (f : Fin 4 → RealTest) :
    fourthCumulant (ρ.map (fun ω => c • ω)) e f = c ^ 4 * fourthCumulant ρ e f := by
  have h₂ (u v : SpinTest 2) :
      (∫ ω, ω u * ω v ∂(ρ.map (fun ω => c • ω)).toMeasure) =
        c ^ 2 * ∫ ω, ω u * ω v ∂ρ.toMeasure := by
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      mixedMoment_map_smul ρ c ![u,v]
  have h₄ := mixedMoment_map_smul ρ c (fun i => directionalTest e (f i))
  unfold mixedMoment at h₄
  simp only [fourthCumulant, h₄, h₂, wickSum_scale, mul_sub]

theorem normProduct_map_smul (ρ : FieldLaw 2) (c : Spacing) (e : SpinSpace 2)
    (f : Fin 4 → RealTest) :
    normProduct (ρ.map (fun ω => c.val • ω)) e f = c.val ^ 4 * normProduct ρ e f := by
  have h₂ (u : SpinTest 2) :
      (∫ ω, (ω u) ^ 2 ∂(ρ.map (fun ω => c.val • ω)).toMeasure) =
        c.val ^ 2 * ∫ ω, (ω u) ^ 2 ∂ρ.toMeasure := by
    simpa only [mixedMoment, Fin.prod_const] using
      mixedMoment_map_smul ρ c.val (fun _ : Fin 2 => u)
  simp only [normProduct, h₂, Real.sqrt_mul (sq_nonneg c.val), Real.sqrt_sq c.property.le,
    Finset.prod_mul_distrib, Fin.prod_const]

theorem deficit_map_smul (ρ : FieldLaw 2) (c : Spacing) (e : SpinSpace 2)
    (f : Fin 4 → RealTest) :
    deficit (ρ.map (fun ω => c.val • ω)) e f = deficit ρ e f := by
  rw [deficit, fourthCumulant_map_smul, normProduct_map_smul, ← mul_neg]
  exact mul_div_mul_left _ _ (pow_ne_zero 4 c.property.ne')

/-- The strict inequalities need only one known non-Gaussian limit.
All moments in the new unit converge along the full mesh. -/
theorem fullDeficit_of_smul {ν : ProbabilityMeasure (SpinConfiguration 2)} {S F : LatticeFamily}
    {p : RealTest} {a : ℕ → Spacing} {μ ρ : FieldLaw 2}
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ)
    (hd : HasStrictDeficit ν F a ρ) (hm : IsPositiveMultiple μ ρ) (hn : IsNondegenerate μ) :
    FullDeficit ν S p μ ∧ HasNonGaussianMarginal μ := by
  have hfull : FullDeficit ν S p μ := by
    obtain ⟨c,rfl⟩ := hm
    intro e he f hf
    obtain ⟨_,hneg,hpos,_⟩ := hd e he f hf
    have hρ : 0 < normProduct ρ e f := by
      refine lt_of_le_of_ne (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) ?_
      intro h
      rw [deficit, ← h, div_zero] at hpos
      exact lt_irrefl _ hpos
    have hc := pow_pos c.property 4
    have hμ : 0 < normProduct (ρ.map (fun ω => c.val • ω)) e f := by
      rw [normProduct_map_smul]
      exact mul_pos hc hρ
    refine ⟨(Ratio.tendsto_normProduct hl e f).eventually_const_lt hμ, ?_, ?_,
      Ratio.tendsto_deficit hl hμ⟩
    · rw [fourthCumulant_map_smul]
      exact mul_neg_of_pos_of_neg hc hneg
    · rw [deficit_map_smul]
      exact hpos
  have h := hfull (EuclideanSpace.single (0 : Fin 2) 1)
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one) (fun _ => plateau)
    (fun _ => ⟨plateau_ne_zero, plateau_nonneg⟩)
  exact ⟨hfull, marginal_of_fourth_ne hn h.2.1.ne⟩

/-- The original test witnesses remain valid for every positive field unit. -/
theorem nonzero_smul {W : JointDistribution 2 (Fin 2)}
    (h₂ : HasNonzeroTwoPoint (N := 2) W) (h₄ : HasNonzeroTruncatedFourPoint W) (c : Spacing) :
    HasNonzeroTwoPoint (N := 2) (fun n l => ((c.val : ℂ) ^ n) • W n l) ∧
      HasNonzeroTruncatedFourPoint (fun n l => ((c.val : ℂ) ^ n) • W n l) := by
  have hc := Complex.ofReal_ne_zero.mpr c.property.ne'
  refine ⟨fun i => smul_ne_zero (pow_ne_zero 2 hc) (h₂ i), fun i => ?_⟩
  obtain ⟨f,F,P,hF,hP,h⟩ := h₄ i
  refine ⟨f,F,P,hF,hP,?_⟩
  simp only [smul_apply, smul_eq_mul, wickSum_scale]
  exact fun he => h (mul_left_cancel₀ (pow_ne_zero 4 hc) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
