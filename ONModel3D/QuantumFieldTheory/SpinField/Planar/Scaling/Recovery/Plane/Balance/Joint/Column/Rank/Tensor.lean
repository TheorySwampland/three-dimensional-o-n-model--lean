module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Rank
import Mathlib.Tactic.Ring

/-! Rank-one column budgets multiply under tensor products and survive relabeling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open scoped Kronecker

private theorem product_square_le_one {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → ℝ} {g : Y → ℝ} (hf : ∑ x, (f x)^2 ≤ 1) (hg : ∑ y, (g y)^2 ≤ 1) :
    ∑ p : X × Y, (f p.1 * g p.2)^2 ≤ 1 := by
  simp only [Fintype.sum_prod_type,mul_pow]
  rw [← Finset.sum_mul_sum]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hf).trans hg

theorem Rank.tensor {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {A : X → Matrix I I ℝ} {B : Y → Matrix J J ℝ} {b b' : ℝ} (ha : Rank A b) (hb : Rank B b') :
    Rank (fun p : X × Y => A p.1 ⊗ₖ B p.2) (b*b') := by
  obtain ⟨L,_,c,u,v,w,hc,hcb,hu,hv,hw,hA⟩ := ha
  obtain ⟨M,_,d,u',v',w',hd,hdb,hu',hv',hw',hB⟩ := hb
  refine ⟨L × M,inferInstance,fun q => c q.1 * d q.2,
    fun q p => u q.1 p.1 * u' q.2 p.2,
    fun q p => v q.1 p.1 * v' q.2 p.2,
    fun q p => w q.1 p.1 * w' q.2 p.2,
    fun q => mul_nonneg (hc q.1) (hd q.2),?_,
    fun q => product_square_le_one (hu q.1) (hu' q.2),
    fun q => product_square_le_one (hv q.1) (hv' q.2),
    fun q => product_square_le_one (hw q.1) (hw' q.2),?_⟩
  · rw [Fintype.sum_prod_type,← Finset.sum_mul_sum]
    exact mul_le_mul hcb hdb (Finset.sum_nonneg fun m _ => hd m)
      ((Finset.sum_nonneg fun l _ => hc l).trans hcb)
  · rintro ⟨x,y⟩
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [hA x,hB y,kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring

theorem Rank.relabel {X X' I I' : Type} [Fintype X] [Fintype X'] [Fintype I] [Fintype I']
    {A : X → Matrix I I ℝ} {b : ℝ} (ha : Rank A b) (e : X' ≃ X) (f : I' ≃ I) :
    Rank (fun x => (A (e x)).submatrix f f) b := by
  obtain ⟨L,hL,c,u,v,w,hc,hb,hu,hv,hw,hA⟩ := ha
  refine ⟨L,hL,c,fun l x => u l (e x),fun l i => v l (f i),fun l i => w l (f i),hc,hb,
    fun l => (e.sum_comp (fun x => (u l x)^2)).le.trans (hu l),
    fun l => (f.sum_comp (fun i => (v l i)^2)).le.trans (hv l),
    fun l => (f.sum_comp (fun i => (w l i)^2)).le.trans (hw l),?_⟩
  intro x
  change (A (e x)).submatrix f f = _
  rw [hA (e x)]
  ext i j
  simp only [submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
