module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Expansion

/-! Put the vacuum subtraction on the new limb. This produces one
local element to insert into every open word of the original drawing,
including when the old and new vacuum readings have nonzero jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark Finset PowerSeries
open WordJet (Direction)
open Reconcile
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Book κ) (F : Frame κ)
    (L : Space Direction →ₗ[Direction] Direction) (g : Sphere) (l : ℕ) (c : κ)

def current : Space Direction :=
  C (F.ratio.val^(3*(l+1))) •
    ∑ a, Dynamic.dual b L (F.sink (l+1) g) a c •
      ∑ w, C (F.ends.right a w) • (piece b F L g l w - L (piece b F L g l w) • 1)

theorem read_current (R : Space Direction →ₗ[Direction] Direction) :
    R (current b F L g l c) = C (F.ratio.val^(3*(l+1))) *
      ∑ a, (∑ w, C (F.ends.right a w) *
        (R (piece b F L g l w) - R 1 * L (piece b F L g l w))) *
        Dynamic.dual b L (F.sink (l+1) g) a c := by
  rw [current,map_smul,smul_eq_mul,map_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  rw [map_smul,smul_eq_mul,map_sum,mul_comm]
  refine congrArg (· * _) (sum_congr rfl fun w _ => ?_)
  rw [map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (L (piece _ _ _ _ _ _))]

theorem pair_current (X : Space Direction) :
    L (X * current b F L g l c) = C (F.ratio.val^(3*(l+1))) *
      ∑ a, (∑ w, C (F.ends.right a w) *
        (L (X * piece b F L g l w) - L X * L (piece b F L g l w))) *
        Dynamic.dual b L (F.sink (l+1) g) a c := by
  have h := read_current b F L g l c (L.comp (LinearMap.mul Direction _ X))
  simp only [LinearMap.comp_apply,LinearMap.mul_apply_apply,mul_one] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
