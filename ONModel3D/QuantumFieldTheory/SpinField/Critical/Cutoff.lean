module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Block
import NonzeroQFT.Magnetization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removing a finite spatial cutoff at a fixed positive lattice spacing.
The bound needed for this passage is uniform over spin configurations,
but may depend on the spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint summable_norm_latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

def sampleCoeff (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing) (f : RealTest)
    (x : Site) : ℝ :=
  amplitude ν (meshRadius a) * f (latticePoint a.val x)

theorem summable_norm_coeff (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (f : RealTest) : Summable (fun x => ‖sampleCoeff ν a f x‖) := by
  simp only [sampleCoeff, norm_mul]
  exact (summable_norm_latticePoint a.property f).mul_left _

/-- A scalar coordinate of a truncated vector sum. -/
def cutoff (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing) (i : Fin N)
    (f : RealTest) (S : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  weightedSpin S (sampleCoeff ν a f) σ i

theorem cutoff_eq_sum (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (i : Fin N) (f : RealTest) (S : Finset Site) (σ : SpinConfiguration N) :
    cutoff ν a i f S σ = ∑ x ∈ S, sampleCoeff ν a f x * (σ x).val i := by
  change EuclideanSpace.proj i (∑ x ∈ S, sampleCoeff ν a f x • (σ x).val) = _
  rw [map_sum]
  rfl

theorem continuous_cutoff (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (i : Fin N) (f : RealTest) (S : Finset Site) : Continuous (cutoff ν a i f S) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_weightedSpin S (sampleCoeff ν a f))

theorem norm_cutoff_le (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Spacing)
    (i : Fin N) (f : RealTest) (S : Finset Site) (σ : SpinConfiguration N) :
    ‖cutoff ν a i f S σ‖ ≤ ∑' x, ‖sampleCoeff ν a f x‖ := by
  apply (PiLp.norm_apply_le (weightedSpin S (sampleCoeff ν a f) σ) i).trans
  refine le_trans ?_ ((summable_norm_coeff ν a f).sum_le_tsum S fun _ _ => norm_nonneg _)
  exact norm_sum_le_of_le _ fun x _ => by rw [norm_smul, norm_eq_of_mem_sphere, mul_one]

theorem tendsto_cutoff (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (i : Fin N) (f : RealTest) (σ : SpinConfiguration N) :
    Tendsto (fun S => cutoff ν a i f S σ) atTop (𝓝 (F a σ (componentTest i f))) := by
  simp only [cutoff_eq_sum, sampleCoeff, mul_assoc]
  exact hasSum_component hF a σ i f

/-- One cutoff argument works for powers, exponential moments and other
continuous functions of a single component reading. -/
theorem tendsto_integral_cutoff (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (i : Fin N) (f : RealTest) {g : ℝ → ℝ} (hc : Continuous g) :
    Tendsto (fun S => ∫ σ, g (cutoff ν a i f S σ) ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, g (F a σ (componentTest i f)) ∂ν.toMeasure)) := by
  let R := ∑' x, ‖sampleCoeff ν a f x‖
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun S => (hc.comp (continuous_cutoff ν a i f S)).aestronglyMeasurable)
    (Eventually.of_forall fun S => Eventually.of_forall fun σ => hC _ ?_) (integrable_const _)
    (Eventually.of_forall fun σ => hc.continuousAt.tendsto.comp (tendsto_cutoff hF a i f σ))
  exact abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (norm_cutoff_le ν a i f S σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
