module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Real
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! A real magnetic tap is the sum of the two signed unit charges, with the same radii as in the weighted graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (projection mean continuous_projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open Prediction hiding unit
open Projection
open scoped ComplexConjugate

def field (w q : I → ℝ) (σ : I → Spin 2) := 2 * projection (profile w q) 0 σ

omit [DecidableEq I] in
theorem field_continuous (w q : I → ℝ) : Continuous (field w q) :=
  continuous_const.mul (continuous_projection _ _)

theorem atom_pair (a : I) (p n : I → ℕ) (q : I → ℝ) (σ : I → Spin 2) :
    atom q (p+unit a) n σ + atom q p (n+unit a) σ =
      2 * (Clone.amplitude q (XY.points I σ) a).re * atom q p n σ := by
  rw [atom,atom,atom,show unit a = Clone.single a from rfl,Clone.term_left,Clone.term_right]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem field_step (w q : I → ℝ) (k : ℕ) (p n : I → ℕ) (σ : I → Spin 2) :
    field w q σ ^ (k+1) * atom q p n σ = ∑ a, w a * (field w q σ^k *
      atom q (p+unit a) n σ + field w q σ^k * atom q p (n+unit a) σ) := by
  have he : field w q σ = 2 * ∑ i, w i * (Clone.amplitude q (XY.points I σ) i).re := by
    rw [field,← planar_re,planar,Complex.re_sum]
    simp
  simp_rw [← mul_add,atom_pair]
  rw [pow_succ,he,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem moment (g : Graph I E) (w q : I → ℝ) (k : ℕ) (p n : I → ℕ) :
    (tap w)^[k] (base g) p n q / vacuum g q =
      mean (LY.energy g q) (fun σ => field w q σ^k * atom q p n σ) := by
  induction k generalizing p n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact (LY.moment_eq g q p n).symm
  | succ k ih =>
    have hc (p n : I → ℕ) : Continuous (fun σ => field w q σ ^ k * atom q p n σ) :=
      ((field_continuous w q).pow k).mul (continuous_atom ..)
    have h := (LY.admits g q).1
    simp_rw [field_step w q k p n]
    rw [Function.iterate_succ_apply',tap_apply,ContinuousMap.sum_apply,Finset.sum_div,
      linear_sum _ h _ _ (F := fun a σ => field w q σ^k * atom q (p+unit a) n σ +
        field w q σ^k * atom q p (n+unit a) σ) (fun _ => (hc ..).add (hc ..))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mean_add _ (hc ..) (hc ..) h,ContinuousMap.smul_apply,smul_eq_mul,active,
      ContinuousMap.add_apply,mul_div_assoc,add_div,ih,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
