module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Pairing
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Synthesis
import Mathlib.Tactic

/-! Factor the stabilizer integral as a matrix coefficient
of a contraction. The norm bound will be taken in the target
Hilbert space, so no factor of the carrier dimension remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}
variable (hR : IsType R) (hU : ∀ y, Continuous (fun g => U g y))
  (hn : ∀ g y, ‖U g y‖ = ‖y‖)
variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ (Carrier d))

theorem trace_orthonormal (A : Module.End ℂ (Carrier d)) :
    LinearMap.trace ℂ _ A = ∑ i, ⟪e i,A (e i)⟫_ℂ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => LinearMap.toMatrixOrthonormal_apply_apply e A i i

omit [CompleteSpace W] in
theorem trace_vector (A : Module.End ℂ (Carrier d)) (v w : W) (g : H N) :
    conj (LinearMap.trace ℂ _ (A * R g.val)) * ⟪v,U g w⟫_ℂ =
      ∑ i, ⟪v,vector R U (e i) w (A.adjoint (e i)) g⟫_ℂ := by
  simp only [trace_orthonormal e, map_sum, Finset.sum_mul, inner_conj_symm,
    vector, inner_smul_right, LinearMap.adjoint_inner_right, mul_apply_eq_comp]

def image (A : Module.End ℂ (Carrier d)) (w : W) :=
  ∑ i, intertwine hR hU hn (e i) w (A.adjoint (e i))

theorem factor (A : Module.End ℂ (Carrier d)) (v w : W) :
    (∫ g : H N, conj (LinearMap.trace ℂ _ (A * R g.val)) * ⟪v,U g w⟫_ℂ ∂haar (H N)) =
      ⟪v,image hR hU hn e A w⟫_ℂ := by
  simp_rw [trace_vector e A v w]
  rw [integral_finsetSum _ (fun i _ => integrable_inner hR hU (e i) w (A.adjoint (e i)) v),
    image, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (inner_intertwine hR hU hn _ _ _ _).symm

theorem square_eq (w : W) :
    square e (fun i => intertwine hR hU hn (e i) w) =
      (⟪image hR hU hn e 1 w,w⟫_ℂ).re := by
  simp only [image, LinearMap.adjoint_one, one_apply_eq_self, sum_inner, Complex.re_sum, square]
  exact Finset.sum_congr rfl fun i _ => energy hR hU hn e (e i) w

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
