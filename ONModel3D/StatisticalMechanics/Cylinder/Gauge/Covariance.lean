module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Continuity

/-! The direction correction commutes with every change of transverse orthonormal frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

theorem orthogonal_mul (g k : GroupO N) (v : SpinSpace N) :
    orthogonal (g * k) v = orthogonal g (orthogonal k v) :=
  PiLp.ext fun i => congrFun (Matrix.mulVec_mulVec (fun j => v j) g.val k.val).symm i

theorem orthogonal_one (v : SpinSpace N) : orthogonal 1 v = v :=
  PiLp.ext fun i => congrFun (Matrix.one_mulVec (fun j => v j)) i

theorem eq_of_orthogonal {g k : GroupO N}
    (h : ∀ v : SpinSpace N, orthogonal g v = orthogonal k v) : g = k := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [entry, entry, h]

theorem reflection (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (v w : SpinSpace N) :
    (ℝ ∙ U w)ᗮ.reflection (U v) = U ((ℝ ∙ w)ᗮ.reflection v) := by
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    U.inner_map_map, U.norm_map, map_neg, map_sub, map_nsmul, map_smul]

theorem pick_move (h : H N) (x : Spin N) :
    pick (act h.val x) * h.val = h.val * pick x := by
  apply eq_of_orthogonal
  intro v
  have he : orthogonal h.val (north N).val = (north N).val :=
    congrArg Subtype.val (act_stabilizer h)
  rw [orthogonal_mul, orthogonal_mul, pick, pick, asMatrix_apply, asMatrix_apply]
  have hq := reflection (orthogonal h.val) v ((north N).val - x.val)
  simpa only [map_sub, he] using! hq

theorem adjust_move (h : H N) (x : Spin N) :
    adjust (act h.val x) * h.val = h.val * adjust x := by
  have he := pick_move h (opposite (north N))
  rw [act_opposite, act_stabilizer] at he
  have ht := pick_move h (opposite x)
  rw [act_opposite] at ht
  have hs : (pick (opposite (act h.val x)))⁻¹ * h.val =
      h.val * (pick (opposite x))⁻¹ :=
    inv_mul_eq_iff_eq_mul.mpr ((eq_mul_inv_iff_mul_eq.mpr ht.symm).trans
      (mul_assoc _ _ _))
  rw [adjust, adjust, mul_assoc, hs, ← mul_assoc, he, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end
