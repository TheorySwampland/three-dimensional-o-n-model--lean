module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Suppress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After rescaling the width, the straight vacuum estimate more
than pays for the finite exterior approximation at half the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Real Filter MeasureTheory StatisticalMechanics
open Corner (Circles Rotations)
open Corner.Thin (fee)
open NonGaussian (betaChi)
open Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}

theorem decay :
    Tendsto (fun s : ℝ => 4*exp (-(s^16))) atTop (𝓝[>] 0) := by
  have hp : Tendsto (fun s : ℝ => s^16) atTop atTop := tendsto_pow_atTop (by decide)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun _ => mul_pos (by norm_num) (exp_pos _)⟩
  simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).const_mul (4:ℝ)

theorem root_decay (s : ℝ) :
    (4*exp (-(s^16)))^((1:ℝ)/2) ≤ 2*exp (-(5*(s/2)^16)) := by
  rw [← sqrt_eq_rpow,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,pow_two (exp _),← exp_add,show (2:ℝ)^2 = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  linarith only [show 0 ≤ s^16 by positivity]

theorem vacuum_decay [TopologicalSpace.SeparableSpace H] [V.NeBot] (q : Lower.Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop, 4*exp (-(s^16)) ≤ 1/8 ∧
      fee G (1/100) (1/8) (4*exp (-(s^16))) ≤ ENNReal.ofReal (C*exp (-(5*(s/2)^16))) := by
  obtain ⟨K,hK,h⟩ := Corner.Thin.box_power q hν ht hV
    (by norm_num : (0:ℝ) < 1/100) (by norm_num : (1:ℝ)/100 < 1/8)
    (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨K*2,by positivity,?_⟩
  filter_upwards [decay.eventually h,(tendsto_nhdsWithin_iff.mp decay).1.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/8)] with s hs hd
  refine ⟨hd.le,hs.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_decay s) hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
