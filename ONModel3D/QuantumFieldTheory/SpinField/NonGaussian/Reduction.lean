module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Result

/-! Reduction of the simultaneous XY conclusions to one diagonal test.
No limit or reconstruction is selected separately for a particular quartet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open Critical MeasureTheory QFTInfra.WightmanAxiom

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- A failure of diagonal Wick factorization has a definite sign. The
separation and analytic continuation arguments take place in this limit. -/
theorem strict_of_not_diagonal (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hj : JointMeshLimit ν F a μ S)
    (hl : IsSpinLimit ν F a μ S W) (h : ¬ DiagonalWick μ) :
    HasStrictDeficit ν F a μ := by
  have hi := Mesh.input_of_free hν
  have he : ‖(EuclideanSpace.single (0 : Fin 2) 1 : SpinSpace 2)‖ = 1 :=
    (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  have hn := Mesh.cumulant_nonpos_of_free hν hF hl he
  apply Ratio.hasStrictDeficit_of_component hi.symmetric hi.reflected.stationary
    hi.positive.twoPoint_nonneg hF hl.mesh hl.convergence hl.nondegenerate 0
  apply Wick.negative_of_diagonal hi hj hl 0 hn
  obtain ⟨f,hf⟩ := not_forall.mp h
  obtain ⟨hp,hc⟩ := not_imp.mp hf
  have hne : f ≠ 0 := by
    intro heq
    subst f
    apply hc
    rw [fourthCumulant_repeat]
    simp [directionalTest]
  exact ⟨f,hne,hp,lt_of_le_of_ne (hn (fun _ => f) (fun _ => ⟨hne,hp⟩)) hc⟩

/-- The law, Schwinger moments, Wightman distributions and all the
window tests below are witnessed on the same strictly decreasing mesh. -/
theorem exists_limit_of_not_vanishing (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (h : ¬ VanishingFourth ν F) :
    ∃ (a : ℕ → Spacing) (μ : FieldLaw 2) (S : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)),
      StrictAnti a ∧ (∀ j, (a j).val ≤ 1) ∧ IsSpinLimit ν F a μ S W ∧
      HasNonGaussianMarginal μ ∧ HasNonzeroTwoPoint (N := 2) W ∧
      HasNonzeroTruncatedFourPoint W ∧ HasStrictDeficit ν F a μ := by
  obtain ⟨a,μ,S,W,ha,hfine,hj,hl,hw⟩ := exists_nonwick_mesh (Mesh.input_of_free hν) hF h
  have hd := strict_of_not_diagonal hν hF hj hl hw
  obtain ⟨ht,h₂⟩ := Wick.of_strict_deficit hl hd
  exact ⟨a,μ,S,W,ha,hfine,hl,hd.marginal hl.nondegenerate,h₂,ht,hd⟩

/-- The converse uses just the first coordinate of a single repeated plateau. -/
theorem not_vanishing_of_strict (hl : IsSpinLimit ν F a μ S W)
    (hd : HasStrictDeficit ν F a μ) : ¬ VanishingFourth ν F := by
  intro hw
  have he : ‖(EuclideanSpace.single (0 : Fin 2) 1 : SpinSpace 2)‖ = 1 :=
    (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  have hc := (hd _ he (fun _ => plateau) (fun _ => ⟨plateau_ne_zero,plateau_nonneg⟩)).2.1
  exact hc.ne (hw.diagonal hl.mesh hl.convergence plateau plateau_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
end
