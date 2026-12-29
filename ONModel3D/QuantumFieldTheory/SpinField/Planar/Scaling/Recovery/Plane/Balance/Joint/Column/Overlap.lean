module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Projective.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Overlap.Factors
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Mass.Scale
import Mathlib.Tactic.Ring

/-! Gluing the two column groups along their unused side legs gives the
overlap budget for the remaining two time ends and open side legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix Finset
open Optimize (D)
open scoped Kronecker

variable {I J E F K O U : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype F]
    [Fintype K] [Fintype O] [Fintype U] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq U]

theorem overlap (σ : I × J ≃ E × F) (V : Matrix U (D I × K) ℝ) (W : Matrix U (D J × K) ℝ)
    {A : K × O → Matrix E E ℝ} {B : K × O → Matrix F F ℝ} {a b : ℝ}
    (ha : Rank A a) (hb : Rank B b)
    (hcross : ∀ i i' j j' k k', (Vᵀ * W) ((i,i'),k) ((j,j'),k') =
      ∑ o, A (k,o) (σ (i,j)).1 (σ (i',j')).1 * B (k',o) (σ (i,j)).2 (σ (i',j')).2) :
    Ends.Bound V W (a*b) := by
  obtain ⟨L,_,c,u,v,w,hc,hca,hu,hv,hw,hA⟩ := ha
  obtain ⟨M,_,d,u',v',w',hd,hdb,hu',hv',hw',hB⟩ := hb
  let X (p : L × M) := timeFactor σ (v p.1) (v' p.2)
  let Y (p : L × M) := timeFactor σ (w p.1) (w' p.2)
  let Z (p : L × M) := (c p.1 * d p.2) • sideFactor (u p.1) (u' p.2)
  have hX (p : L × M) : ((X p)ᵀ * X p).trace ≤ 1 := timeFactor_trace σ (hv p.1) (hv' p.2)
  have hY (p : L × M) : ((Y p)ᵀ * Y p).trace ≤ 1 := timeFactor_trace σ (hw p.1) (hw' p.2)
  have he : Vᵀ * W = ∑ p, (X p ⊗ₖ Y p) ⊗ₖ Z p := by
    ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,k'⟩
    rw [hcross]
    simp only [hA,hB,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      kronecker_apply,X,Y,Z,timeFactor,sideFactor,Matrix.of_apply,Matrix.mul_apply,
      Matrix.transpose_apply,Fintype.sum_prod_type]
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun o _ => by ring
  have hZ (p : L × M) : nuclear (Z p) ≤ c p.1 * d p.2 := by
    change mass ((c p.1 * d p.2) • sideFactor (u p.1) (u' p.2)) ≤ _
    rw [mass_smul,abs_of_nonneg (mul_nonneg (hc p.1) (hd p.2))]
    exact mul_le_of_le_one_right (mul_nonneg (hc p.1) (hd p.2)) (sideFactor_mass (hu p.1) (hu' p.2))
  have hbound : (∑ p, nuclear (Z p)) ≤ a*b := calc
    _ ≤ ∑ p : L × M, c p.1 * d p.2 := sum_le_sum fun p _ => hZ p
    _ = (∑ l, c l) * (∑ m, d m) := by rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul hca hdb (sum_nonneg fun m _ => hd m) ((sum_nonneg fun l _ => hc l).trans hca)
  intro P Q R S hP hQ hR hS
  exact (Ends.bound_of_expansion V W X Y Z he hX hY P Q R S hP hQ hR hS).trans hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
