module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointRadon
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointCell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Motion
public import NonzeroQFT.JointMeasureDensity

/-! Compare the labelled Radon measure to Lebesgue measure on an
open region via the cell-volume estimate and the joint Riemann sum.
The full limit filter and every label choice remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (RepresentsJointMeasure IsMesh summable_norm_joint_latticePoint tendsto_joint_latticeRiemannSum
    separatedConfigRegion isOpen_separatedConfigRegion)
open scoped ENNReal NNReal Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {i : Fin N} {n : ℕ} {ρ : Measure (Config 2 n)}

theorem JointConvergence.restrict_of_cellBound (h : JointConvergence ν a M L)
    (ha : Vanishing a) (l : ∀ n, Fin n → Fin N)
    (hρ : RepresentsJointMeasure (fun m => M m (l m)) n ρ)
    {U : Set (Config 2 n)} (hu : IsOpen U) (C : ℝ≥0)
    (hc : ∀ᶠ j in atTop, ∀ z : Fin n → Site, jointPoint (a j) z ∈ U →
      |jointWeight ν (a j) (l n) z| ≤ (C:ℝ) * (a j).val^(3*n)) :
    ρ.restrict U ≤ (C:ℝ≥0∞) • volume.restrict U := by
  have := h.neBot
  let : ρ.Regular := hρ.1
  apply NonzeroQFT.measure_restrict_le_smul_of_integral_contDiff_le ρ volume hu C
  intro f hf hs ht hp
  let F := (hs.toSchwartzMap hf).postcompCLM Complex.ofRealCLM
  have he (x) : F x = (f x:ℂ) := rfl
  have hF : HasCompactSupport ⇑F := hs.comp_left (g := Complex.ofReal) rfl
  have heq : (M n (l n) F).re = ∫ x, f x ∂ρ := by
    rw [(hρ.2 F hF).2]
    simp only [he,integral_complex_ofReal,Complex.ofReal_re]
  rw [← heq]
  have hmesh : IsMesh (fun j => (a j).val) := ⟨fun j => (a j).property,ha⟩
  have hfst := jointFilter_fst.mono_left h.le
  have hleft := (Complex.continuous_re.tendsto _).comp (h.tsum (l n) F)
  have hright := ((tendsto_joint_latticeRiemannSum hmesh hf.continuous hs).const_mul (C:ℝ)).comp hfst
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [hfst.eventually hc] with p hj
  let b := a p.1
  have hsum : Summable (fun z : Fin n → Site => f (jointPoint b z)) := by
    have hm := summable_norm_joint_latticePoint b.property n F
    simp only [he,Complex.norm_real,Real.norm_of_nonneg (hp _)] at hm
    exact hm
  have hl := (summable_jointTerm ν b (l n) F).hasSum.mapL Complex.reCLM
  have hr := (hsum.mul_left (b.val^(3*n))).hasSum.mul_left (C:ℝ)
  refine le_of_tendsto_of_tendsto' hl hr fun Z => Finset.sum_le_sum fun z _ => ?_
  change ((jointWeight ν b (l n) z : ℂ) * F (jointPoint b z)).re ≤
    (C:ℝ) * (b.val^(3*n) * f (jointPoint b z))
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re,← mul_assoc]
  by_cases hz : jointPoint b z ∈ U
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hj z hz)) (hp _)
  · have hz' : f (jointPoint b z) = 0 :=
      Function.notMem_support.mp (fun h' => hz (ht (subset_tsupport _ h')))
    rw [hz',mul_zero,mul_zero]

theorem JointConvergence.measure_le_separated (h : JointConvergence ν a M L)
    (ha : Vanishing a) (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : LatticeSourceEstimate ν i)
    (l : ∀ n, Fin n → Fin N) (hρ : RepresentsJointMeasure (fun m => M m (l m)) n ρ)
    (R : ℕ) (r : ℝ) (hr' : 0 < r) :
    ∃ C : ℝ≥0, ρ.restrict (separatedConfigRegion n R r) ≤
      (C:ℝ≥0∞) • (volume : Measure (Config 2 n)).restrict (separatedConfigRegion n R r) := by
  refine ⟨⟨cellConstant n r,(cellConstant_pos n r).le⟩,
    h.restrict_of_cellBound ha l hρ (isOpen_separatedConfigRegion ..) _ ?_⟩
  exact Eventually.of_forall fun j z hz =>
    he.cell_bound hr hs hp.twoPoint_nonneg (a j) (l n) z hr' (fun u v huv => (hz.2 u v huv).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
