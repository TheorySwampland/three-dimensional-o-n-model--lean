module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Tree

/-! Linearity of a chain in its inner word. A finite mixture of inner
words can be formed either before or after the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit cut coef mark run)

variable {κ : Type} [Fintype κ] (K : Kernel 2) (Δ : ℝ) (k : Kit κ)

private theorem coef_smul (a : ℝ) (T : Mobius.Table) (i : κ) :
    coef K Δ k.entry k.outer i (a • T) = a * coef K Δ k.entry k.outer i T := by
  unfold coef
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm]

private theorem coef_add (S T : Mobius.Table) (i : κ) :
    coef K Δ k.entry k.outer i (S + T) =
      coef K Δ k.entry k.outer i S + coef K Δ k.entry k.outer i T := by
  simp only [coef,mul_add,map_add,Finset.sum_add_distrib]

/-- The elimination on the unit sphere is linear in its input. -/
def cutter : Mobius.Table →ₗ[ℝ] Mobius.Table where
  toFun := cut K Δ k.entry k.inner k.outer
  map_add' S T := by
    simp only [cut,coef_add K Δ k,add_smul,Finset.sum_add_distrib]
    rw [add_sub_add_comm]
  map_smul' a T := by
    simp only [RingHom.id_apply,cut,coef_smul K Δ k,mul_smul,smul_sub,Finset.smul_sum]

theorem cut_mix {ι : Type} [Fintype ι] (a : ι → ℝ) (T : ι → Mobius.Table) :
    cut K Δ k.entry k.inner k.outer (∑ i, a i • T i) =
      ∑ i, a i • cut K Δ k.entry k.inner k.outer (T i) := by
  change cutter K Δ k _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (cutter K Δ k) _ _

theorem run_mix {ι : Type} [Fintype ι] (B : ℝ) (x : Point 2) (r : ℝ) (n : ℕ)
    (a : ι → ℝ) (T : ι → Mobius.Table) :
    run K Δ k B x r n (∑ i, a i • T i) = ∑ i, a i • run K Δ k B x r n (T i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,ih,mark,map_sum,map_smul,cut_mix K Δ k]

omit [Fintype κ] in
theorem mixture_value {ι ρ : Type} [Fintype ι] [Fintype ρ] (K : Kernel 2) (a : ι → ℝ) (b : ρ → ℝ)
    (v : ι → Mobius.Table) (w : ρ → Mobius.Table) :
    Mobius.Table.value K ((∑ i, a i • v i) * ∑ j, b j • w j) =
      ∑ t : ι × ρ, (a t.1 * b t.2) * Mobius.Table.value K (v t.1 * w t.2) := by
  rw [Finset.sum_mul,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
