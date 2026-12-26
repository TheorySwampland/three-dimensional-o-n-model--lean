module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Support

/-! Compute the trace on a continuous eigenspace by carrying an
orthonormal basis back from its Hilbert realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

def carry (N L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ) :
    level N L β b E ≃ₗ[ℂ] room N L β (value b E) :=
  Vacuum.eigEquiv N L β (value_ne hb E)

theorem carry_val (hb : 0 < b) (x : level N L β b E) :
    (carry N L β hb E x).val = lift x.val := rfl

/-- Continuous representative of a Hilbert eigenvector at a labelled energy. -/
def wave (hb : 0 < b) (x : room N L β (value b E)) : Wave N L :=
  ((carry N L β hb E).symm x).val

theorem lift_wave (hb : 0 < b) (x : room N L β (value b E)) :
    lift (wave hb x) = x.val := by
  rw [wave, ← carry_val hb, LinearEquiv.apply_symm_apply]

theorem B_wave (hb : 0 < b) (x : room N L β (value b E)) :
    B N L β (wave hb x) = value b E • wave hb x :=
  Module.End.mem_eigenspace_iff.mp ((carry N L β hb E).symm x).property

theorem inner_wave (hb : 0 < b) (n : ℕ) (s : Layer N L) (x : room N L β (value b E)) :
    ⟪part β (value b E) (strip N L β n s),x⟫_ℂ =
      value b E ^ (n + 1) * wave hb x s := by
  rw [inner_strip, ← lift_wave hb x, Vacuum.smooth_lift, B_wave hb,
    ContinuousMap.smul_apply, smul_eq_mul, pow_succ, mul_assoc]

theorem trace_eq {ι : Type} [Fintype ι] (hb : 0 < b)
    (a : OrthonormalBasis ι ℂ (room N L β (value b E)))
    (F : Module.End ℂ (level N L β b E)) :
    LinearMap.trace ℂ _ F = ∑ i, Large.Charge.dot (law N L) (wave hb (a i))
      (F ((carry N L β hb E).symm (a i))).val := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (a.toBasis.map (carry N L β hb E).symm), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Module.Basis.map_repr,Module.Basis.map_apply,
    LinearEquiv.trans_apply,LinearEquiv.symm_symm,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,Submodule.coe_inner,← Vacuum.inner_lift,lift_wave hb]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
