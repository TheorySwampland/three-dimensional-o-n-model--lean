module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Smearing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Result

/-! The lattice sign controls the whole smeared cumulant. A larger
nonnegative window in every slot dominates even a signed quartet
at each fine spacing and along the prescribed limiting sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical Filter MeasureTheory QFTInfra.WightmanAxiom StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
  {f g : Fin 4 → RealTest}

theorem free_latticeCumulant_nonpos {β : ℝ} (hb : 0 ≤ β) :
    ∀ x, latticeCumulant (XY.freeState β) x ≤ 0 :=
  latticeCumulant_nonpos_of_four_le (Bridge.freeState_four_le hb 0)

/-- Domination is termwise in the full lattice sum. In particular
no distinctness or separation of the sampled points is required. -/
theorem Input.grid_domination (h : Input ν) (hF : IsNormalized ν F)
    (h4 : ∀ x, latticeCumulant ν x ≤ 0) {b : Spacing} (hb : b.val ≤ 1)
    (hfg : ∀ i x, |f i x| ≤ g i x) :
    |fourthCumulant (ν.map (F b)) (EuclideanSpace.single (0 : Fin 2) 1) f| ≤
      -fourthCumulant (ν.map (F b)) (EuclideanSpace.single (0 : Fin 2) 1) g := by
  rw [← Real.norm_eq_abs]
  apply (h.hasSum_cumulant hF hb f).norm_le_of_bounded (h.hasSum_cumulant hF hb g).neg
  intro x
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_of_nonpos (h4 x), ← mul_neg]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (neg_nonneg.mpr (h4 x))
  intro i _
  have hp := amplitude_pos h.positive.twoPoint_nonneg (meshRadius_pos b)
  rw [sampleCoeff, sampleCoeff, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hfg i _) hp.le

/-- All four slots and their pairings converge on the given mesh. -/
theorem Input.cumulant_domination (h : Input ν) (hF : IsNormalized ν F)
    (hL : IsSpinLimit ν F a μ S W) (h4 : ∀ x, latticeCumulant ν x ≤ 0)
    (hfg : ∀ i x, |f i x| ≤ g i x) :
    |fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) f| ≤
      -fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) g := by
  apply le_of_tendsto_of_tendsto
    (Ratio.tendsto_fourthCumulant hL.convergence _ f).abs
    (Ratio.tendsto_fourthCumulant hL.convergence _ g).neg
  filter_upwards [Tendsto.eventually_le_const zero_lt_one hL.mesh] with j hj
  exact h.grid_domination hF h4 hj hfg

theorem Input.cumulant_nonpos (h : Input ν) (hF : IsNormalized ν F)
    (hL : IsSpinLimit ν F a μ S W) (h4 : ∀ x, latticeCumulant ν x ≤ 0)
    (f : Fin 4 → RealTest) (hf : IsQuartet f) :
    fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) f ≤ 0 := by
  have hd : ∀ i x, |f i x| ≤ f i x := fun i x => (abs_of_nonneg ((hf i).2 x)).le
  exact neg_nonneg.mp ((abs_nonneg _).trans (h.cumulant_domination hF hL h4 hd))

/-- In the actual free state this bound applies in every unit direction. -/
theorem cumulant_domination_of_free {β : ℝ} [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (hF : IsNormalized ν F) (hL : IsSpinLimit ν F a μ S W)
    {e : SpinSpace 2} (he : ‖e‖ = 1) (hfg : ∀ i x, |f i x| ≤ g i x) :
    |fourthCumulant μ e f| ≤ -fourthCumulant μ e g := by
  have h := input_of_free hν
  have h4 : ∀ x, latticeCumulant ν x ≤ 0 := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_boundary]
    exact free_latticeCumulant_nonpos Threshold.beta_pos.le
  have heq := Ratio.fourthCumulant_eq_component h.symmetric
    ((Tendsto.eventually_le_const zero_lt_one hL.mesh).mono fun _ hj =>
      eq_latticeField h.positive.twoPoint_nonneg hF hj) hL.convergence 0 he
  rw [heq f, heq g]
  exact h.cumulant_domination hF hL h4 hfg

theorem cumulant_nonpos_of_free {β : ℝ} [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (hF : IsNormalized ν F) (hL : IsSpinLimit ν F a μ S W)
    {e : SpinSpace 2} (he : ‖e‖ = 1) (f : Fin 4 → RealTest) (hf : IsQuartet f) :
    fourthCumulant μ e f ≤ 0 := by
  have hd : ∀ i x, |f i x| ≤ f i x := fun i x => (abs_of_nonneg ((hf i).2 x)).le
  exact neg_nonneg.mp ((abs_nonneg _).trans (cumulant_domination_of_free hν hF hL he hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
