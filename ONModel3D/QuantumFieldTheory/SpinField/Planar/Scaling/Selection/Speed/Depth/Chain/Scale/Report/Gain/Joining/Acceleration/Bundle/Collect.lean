module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Multilinear
import Mathlib.Tactic.Positivity

/-! Turn coefficient maps on individual supports into one
coefficient on the complete layer. The norm is controlled by
the same support estimate, with no sum over the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C : ℝ} (f : ∀ X : Finset Site, G [×n]→L[ℝ] Space F u r X)
    (ha : 0 < A) (hc : 0 ≤ C) (hf : ∀ X, weight A X * ‖f X‖ ≤ C)

include hf in
theorem small_bound (x : Site) :
    ‖(home x).compContinuousMultilinearMap (f {x})‖ ≤ C := by
  have hh := hf {x}
  rw [weight_single,one_mul] at hh
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (home_norm _)).trans hh)

include ha hf in
theorem large_bound (X : SupportIndex) :
    ‖weight A X.val • f X.val‖ ≤ C := by
  refine (ContinuousMultilinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg (weight_pos ha X.val).le]
  exact hf _

def assemble : G [×n]→L[ℝ] Activity F u r :=
  (multi (fun x => (home x).compContinuousMultilinearMap (f {x})) hc
    (small_bound f hf)).prod
      (multi (fun X : SupportIndex => weight A X.val • f X.val) hc (large_bound f ha hf))

theorem assemble_bound : ‖assemble f ha hc hf‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun x => ?_
  rw [assemble,ContinuousMultilinearMap.prod_apply,Prod.norm_def]
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_multi _ _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_multi _ _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

theorem assemble_small (x : Fin n → G) (y : Site) :
    (assemble f ha hc hf x).1 y = home y (f {y} x) := rfl

theorem assemble_large (x : Fin n → G) (Y : SupportIndex) :
    (assemble f ha hc hf x).2 Y = weight A Y.val • f Y.val x := rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
