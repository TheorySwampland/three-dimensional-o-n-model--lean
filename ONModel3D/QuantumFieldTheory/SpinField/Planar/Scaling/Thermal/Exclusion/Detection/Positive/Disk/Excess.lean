module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Rare

/-! The excess above the comparison wave is a continuous
functional of the trial vector. Its restriction to continuous
angles is an ordinary positive part on the lattice. -/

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

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open Cross.Plane (State)

theorem reset_lipschitz : LipschitzWith 1 (reset S) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (reset S x) (reset S y),Lp.coeFn_sub x y,reset_ae S x,
    reset_ae S y] with p he hf hx hy
  rw [he,hf,Pi.sub_apply,Pi.sub_apply,hx,hy,← sub_smul,norm_smul,
    (column S).unit,mul_one,Real.norm_eq_abs]
  exact abs_norm_sub_norm_le ..

variable (hh : 1 ≤ h)

def excess (K : ℝ) (x : State) : ℝ :=
  let w := rim S hh x
  ‖Split.clip S (w - K • reset S w)‖

theorem excess_continuous (K : ℝ) : Continuous (excess S hh K) :=
  ((Split.clip_continuous S).comp ((rim S hh).continuous.sub
    (((reset_lipschitz S).continuous.comp (rim S hh).continuous).const_smul K))).norm

theorem trial_excess {F : Observable} (hf : DependsOn F (plane 0)) (K : ℝ) :
    excess S hh K (trial h F) = ‖Lp.posPart (Cross.Plane.embed
      (trial h F - K • trial h (companion S F)))‖ := by
  unfold excess
  dsimp only
  rw [← comparison S hh hf,← map_smul,← map_sub,Split.clip_norm]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
