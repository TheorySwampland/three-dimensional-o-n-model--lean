module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Regular

/-! Construct regularized nonnegative cells from the conditional
Gibbs density and a measurable labeling of interior and rim spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Outer Rim Core Space Cells Nonnegative Base)

variable {S : Mask h} {J : Type} [Fintype J] {δ : ℝ} (b : Bin S J) (hd : 0 < δ)

def cells : Cells S J where
  bin z := Partition.regularize (b.piece z) (b.orthogonal z) hd
  measurable := by
    have hc : Continuous (fun v : J → Space S => fun i =>
        (Real.sqrt (‖v i‖^2 + δ))⁻¹ • v i) := by
      refine continuous_pi fun i => ?_
      exact (((((continuous_apply i).norm.pow 2).add continuous_const).sqrt).inv₀
        (fun _ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hd)).ne')).smul (continuous_apply _)
    exact (hc.comp_stronglyMeasurable b.family).aestronglyMeasurable

theorem cells_nonnegative : Nonnegative (b.cells hd) := by
  refine .of_forall fun z j => ?_
  let a := (Real.sqrt (‖b.piece z j‖ ^ 2 + δ))⁻¹
  filter_upwards [b.piece_nonneg z j,Lp.coeFn_smul a (b.piece z j)] with x hx he
  change 0 ≤ (a • b.piece z j : Space S) x
  rw [he,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hx

def sum (g : J → ℝ) (z : Outer S) := ∑ j, g j • b.piece z j

theorem residual_bound (v : Space S) (g : J → ℝ) (z : Outer S)
    {C : ℝ} (hg : ∀ j, ‖g j‖ ≤ C) :
    dist (((b.cells hd).bin z).compress v) v ≤
      2 * dist v (b.sum g z) + Fintype.card J * C * Real.sqrt δ :=
  residual (b.piece z) (b.orthogonal z) hd v g hg

theorem sum_ae (g : J → ℝ) (z : Outer S) :
    ∀ᵐ x ∂prior (Core S), b.sum g z x = g (b.label (z,x)) * root S z x := by
  have hm (j : J) : ∀ᵐ x ∂prior (Core S),
      (g j • b.piece z j : Space S) x =
        g j * (b.region z j).indicator (root S z) x := by
    filter_upwards [b.piece_ae z j,Lp.coeFn_smul (g j) (b.piece z j)] with x hx he
    rw [he,Pi.smul_apply,hx,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hm,Lp.coeFn_fun_finsetSum Finset.univ
    (fun j => g j • b.piece z j)] with x hx he
  rw [sum,he]
  simp only [hx]
  rw [Finset.sum_eq_single (b.label (z,x))]
  · rw [Set.indicator_of_mem (show x ∈ b.region z (b.label (z,x)) from rfl)]
  · intro j _ hj
    rw [Set.indicator_of_notMem (show x ∉ b.region z j from fun h => hj (Eq.symm h)),mul_zero]
  simp

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
