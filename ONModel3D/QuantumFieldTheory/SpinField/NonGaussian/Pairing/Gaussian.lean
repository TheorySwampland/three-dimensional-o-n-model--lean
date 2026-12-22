module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Selection
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GaussianMoment

/-! From a vanishing diagonal fourth cumulant to the full joint Wick law.
The equality for signed vector tests uses the sign of each word deficit
before passing from one coordinate to the two-component field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical MeasureTheory ProbabilityTheory QFTInfra.WightmanAxiom

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}
  {a : ℕ → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)}

theorem wickMoment_repeat (μ : FieldLaw 2) (u : SpinTest 2) (n : ℕ) :
    wickMoment μ (fun _ : Fin n => u) = diagonal (∫ ω, (ω u)^2 ∂μ.toMeasure) n := by
  simp only [wickMoment, ← sq, pairSum_const, Finset.card_univ, Fintype.card_fin]

theorem gap_diagonal (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hl : IsSpinLimit ν F a μ M W) (hd : DiagonalWick μ)
    (h : IntegrableWords μ) (n : ℕ) (f : RealTest) (hf : ∀ x, 0 ≤ f x) :
    h.gap n (fun _ => componentTest 0 f) = 0 := by
  rw [h.gap_apply, sub_eq_zero, wickMoment_repeat]
  simp only [mixedMoment, Fin.prod_const]
  induction n using Nat.twoStepInduction with
  | zero => simp [diagonal]
  | one => simpa only [diagonal,pow_one] using (hl.nondegenerate.1 (componentTest 0 f)).symm
  | more n ih _ =>
    rw [diagonal,LeeYang.moment_step_of_diagonal hν hF hl hd hf n,ih]

/-- Wick factorization at every order for independently chosen vector tests. -/
theorem vector_wick_of_diagonal (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hl : IsSpinLimit ν F a μ M W)
    (hd : DiagonalWick μ) {n : ℕ} (g : Fin n → SpinTest 2) :
    mixedMoment μ g = wickMoment μ g := by
  have h := integrableWords_of_limit hl.convergence
  exact h.vector_wick (limit_wordBound hν hF hl.mesh hl.convergence) hl.moments
    (gap_diagonal hν hF hl hd h n) g

theorem gaussian_of_diagonal (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hl : IsSpinLimit ν F a μ M W)
    (hd : DiagonalWick μ) (u : SpinTest 2) :
    IsGaussian (μ.toMeasure.map (fun ω => ω u)) := by
  have hu : AEMeasurable (fun ω : Field 2 => ω u) μ.toMeasure :=
    (continuous_eval_const u).measurable.aemeasurable
  have : IsProbabilityMeasure (μ.toMeasure.map (fun ω => ω u)) :=
    (Measure.isProbabilityMeasure_map_iff hu).mpr inferInstance
  have hpow (n : ℕ) : (∫ x : ℝ, x^n ∂μ.toMeasure.map (fun ω => ω u)) =
      ∫ ω, (ω u)^n ∂μ.toMeasure :=
    integral_map hu (continuous_id.pow n).aestronglyMeasurable
  have he (n : ℕ) : (∫ ω, (ω u)^n ∂μ.toMeasure) =
      diagonal (∫ ω, (ω u)^2 ∂μ.toMeasure) n := by
    simpa only [mixedMoment,Fin.prod_const,wickMoment_repeat] using
      vector_wick_of_diagonal hν hF hl hd (fun _ : Fin n => u)
  apply OrderedPhase.isGaussian_of_moment_recurrence
  · intro n
    apply (integrable_map_measure (continuous_id.pow n).aestronglyMeasurable hu).mpr
    simpa only [Function.comp_def,Pi.pow_apply,id_eq,Fin.prod_const] using
      (hl.convergence.2 n (fun _ => u)).1
  · exact (integral_map hu continuous_id.aestronglyMeasurable).trans (hl.nondegenerate.1 u)
  · intro n
    rw [hpow,hpow,hpow,he (n+2),diagonal,he n]

theorem diagonal_iff (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hl : IsSpinLimit ν F a μ M W) :
    DiagonalWick μ ↔ ¬ HasNonGaussianMarginal μ := by
  constructor
  · rintro hd ⟨u,hu⟩
    exact hu (gaussian_of_diagonal hν hF hl hd u)
  · intro hg f _
    by_contra hn
    exact hg (marginal_of_fourth_ne hl.nondegenerate hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
