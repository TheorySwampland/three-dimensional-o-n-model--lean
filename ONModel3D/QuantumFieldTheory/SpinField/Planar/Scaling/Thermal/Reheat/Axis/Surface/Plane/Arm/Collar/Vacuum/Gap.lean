module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
import Mathlib.Tactic.Linarith

/-! The mean-square gap survives bounded mixing on the finite tables of varying temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Recovery.Plane.Hole (Reading)
open Recovery.Relay.Label (clip clip_nonneg clip_eq)
open NonGaussian (betaChi)
open scoped Topology

export Recovery.Plane.Arm.Collar (rule_clip quotient quotient_nonneg quotient_eq rule_quotient)

variable (β : ℕ → Length.Band)

/-- The mean-square distance between a finite table and a reading. -/
def gap (F : Law.FunctionSpace) (b : ℕ → Reading) (p : Index) : ℝ :=
  ∑ w : Law.Words p, Law.mass β p w * (F p w - (b p.1).wave p w)^2

theorem gap_nonneg (F : Law.FunctionSpace) (b : ℕ → Reading) (p : Index) : 0 ≤ gap β F b p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (UniqueCFT.Entropy.weight_nonneg _ _) (sq_nonneg _)

theorem gap_mix {K : ℝ} {h : ℝ → ℝ → ℝ} (hh : Rule K h) {U : Filter ℕ} {F H : Law.FunctionSpace}
    {b c : ℕ → Reading} (hF : Tendsto (gap β F b) (mesh U) (𝓝 0))
    (hH : Tendsto (gap β H c) (mesh U) (𝓝 0)) :
    Tendsto (gap β (fun p w => h (F p w) (H p w)) fun i => mix h hh.le_one (b i) (c i))
      (mesh U) (𝓝 0) := by
  have hs := (hF.sqrt.add hH.sqrt).const_mul K
  simp only [Real.sqrt_zero,add_zero,mul_zero] at hs
  refine squeeze_zero' (.of_forall fun _ => gap_nonneg β _ _ _) ?_ hs
  filter_upwards [eventually_fit U b,eventually_fit U c] with p hb hc
  have hm (w : Law.Words p) : 0 ≤ Law.mass β p w := UniqueCFT.Entropy.weight_nonneg _ _
  have h₁ : ∑ w : Law.Words p, Law.mass β p w = 1 := UniqueCFT.Entropy.sum_weight _ _
  calc
    _ ≤ ∑ w : Law.Words p, K * (Law.mass β p w * |F p w - (b p.1).wave p w| +
        Law.mass β p w * |H p w - (c p.1).wave p w|) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [mix_wave h hh.le_one _ _ hb hc]
      refine (mul_le_mul_of_nonneg_left (hh.modulus _ _ _ _) (hm w)).trans_eq ?_
      ring
    _ = K * (∑ w : Law.Words p, Law.mass β p w * |F p w - (b p.1).wave p w| +
        ∑ w : Law.Words p, Law.mass β p w * |H p w - (c p.1).wave p w|) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (sum_abs_le _ _ _ hm h₁) (sum_abs_le _ _ _ hm h₁)) hh.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
