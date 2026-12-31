module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Definition
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! Regard the full translated matrix element as one vector in
the supremum norm. The bilinear estimate is independent of the
translation, including its time coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open scoped BoundedContinuousFunction

variable (hR : Shift R) (T : H →L[ℂ] H)

theorem element_bound (z v : H) (x : ℝ × ℂ) :
    ‖⟪z,R x (T (R (-x) v))⟫_ℂ‖ ≤ ‖T‖ * ‖z‖ * ‖v‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(R x).norm_map,mul_comm ‖T‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans_eq
    (by rw [(R (-x)).norm_map])) (norm_nonneg _)

def table (hR : Shift R) (T : H →L[ℂ] H) (q : H × H) : (ℝ × ℂ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ⟪q.1,R x (T (R (-x) q.2))⟫_ℂ)
    (continuous_const.inner (𝕜 := ℂ) (hR.joint.comp
      (continuous_id.prodMk (T.continuous.comp ((hR.strong _).comp continuous_neg)))))
    (‖T‖ * ‖q.1‖ * ‖q.2‖) (element_bound T q.1 q.2)

theorem table_apply (z v : H) (x : ℝ × ℂ) :
    table hR T (z,v) x = ⟪z,R x (T (R (-x) v))⟫_ℂ := rfl

theorem table_bound (z v : H) :
    ‖table hR T (z,v)‖ ≤ ‖T‖ * ‖z‖ * ‖v‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr (element_bound T z v)

theorem bilinear : IsBoundedBilinearMap ℝ (table hR T) := by
  constructor
  · intro x y v
    apply BoundedContinuousFunction.ext
    intro u
    exact inner_add_left _ _ _
  · intro c z v
    apply BoundedContinuousFunction.ext
    intro u
    change ⟪c • z,R u (T (R (-u) v))⟫_ℂ = c • ⟪z,R u (T (R (-u) v))⟫_ℂ
    rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,← smul_eq_mul,Complex.coe_smul]
  · intro z v w
    apply BoundedContinuousFunction.ext
    intro u
    simp only [_root_.add_apply,table_apply,map_add,inner_add_right]
  · intro c z v
    apply BoundedContinuousFunction.ext
    intro u
    change ⟪z,R u (T (R (-u) (c • v)))⟫_ℂ = c • ⟪z,R u (T (R (-u) v))⟫_ℂ
    rw [← Complex.coe_smul,map_smul,map_smul,map_smul,inner_smul_right,← smul_eq_mul,Complex.coe_smul]
  refine ⟨‖T‖ + 1,by positivity,fun z v => (table_bound hR T z v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
