module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Centering
import ONModel3D.StatisticalMechanics.Ising.Box
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! At each fixed positive scale the summable atom bound controls the
second moment of every finite partial sum. In one spin dimension the
squared sample coefficients have total mass of order `R⁻²`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics.Ising (inner_one)

theorem tendsto_integral_atom_sq {N : ℕ+} (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (R : Scale) (f : SpinTest N) :
    Tendsto (fun S : Finset Site => ∫ σ, (∑ x ∈ S, atom v R σ x f)^2 ∂ν.toMeasure)
      atTop (𝓝 (∫ σ, (fluctuation v R σ f)^2 ∂ν.toMeasure)) := by
  let b (x : Site) := atomWeight v R x * sampleSeminorm N f
  have hb : Summable b := (summable_atomWeight v R).mul_right _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' x, b x)^2)
    (Eventually.of_forall fun S => ?_) (Eventually.of_forall fun S => ?_)
    (integrable_const _) (ae_of_all _ fun σ => ?_)
  · exact ((continuous_finsetSum S fun x _ =>
      (continuous_eval_const f).comp (continuous_atom v R x)).pow 2).aestronglyMeasurable
  · refine ae_of_all _ fun σ => ?_
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le_of_le S fun x _ => norm_atom_le v R σ x f).trans ?_
    exact hb.sum_le_tsum S fun x _ => mul_nonneg (atomWeight_nonneg v R x) (apply_nonneg _ _)
  · have h : Tendsto (fun S : Finset Site => ∑ x ∈ S, atom v R σ x f) atTop
        (𝓝 (fluctuation v R σ f)) :=
      (hasSum_atom v R σ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) f)
    exact h.pow 2

def scalarSampleWeight (R : Scale) (f : SpinTest 1) (x : Site) : ℝ :=
  R.val ^ (-(5 : ℝ)/2) * f (samplePoint R x) 0

theorem atom_scalar (v : SpinSpace 1) (R : Scale) (σ : SpinConfiguration 1)
    (x : Site) (f : SpinTest 1) :
    atom v R σ x f = scalarSampleWeight R f x * ((σ x).val 0 - v 0) := by
  rw [atom_apply,inner_one,scalarSampleWeight,mul_assoc]
  rfl

theorem sum_scalarSampleWeight_sq_le {R : Scale} (hR : 1 ≤ R.val)
    (f : SpinTest 1) (S : Finset Site) :
    ∑ x ∈ S, scalarSampleWeight R f x ^ 2 ≤
      sampleConstant * (sampleSeminorm 1 f)^2 * R.val⁻¹^2 := by
  have he (v : SpinSpace 1) : v 0 ^ 2 = ‖v‖^2 := by
    rw [sq,← inner_one,real_inner_self_eq_norm_sq]
  simp only [scalarSampleWeight,mul_pow,he,← Finset.mul_sum]
  rw [← Real.rpow_mul_natCast R.property.le,
    show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg R.property.le,Real.rpow_natCast]
  have hpos := R.property
  refine (mul_le_mul_of_nonneg_left (sum_norm_sample_sq_le hR f S) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
