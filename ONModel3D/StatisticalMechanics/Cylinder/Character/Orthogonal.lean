module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Gram
import Mathlib.Tactic

/-! Polarization makes the common eigenbasis orthogonal across
images of different intertwiners, even when the target Hilbert
space is infinite-dimensional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction
variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}

def Separated (R : Action N d) (U : Representation ℂ (H N) W)
    {ι : Type} (e : ι → Carrier d) : Prop :=
  ∀ (F G : IntertwiningMap (restrict R) U) (i j : ι), i ≠ j → ⟪F (e i),G (e j)⟫_ℂ = 0

theorem separated_basis (hR : IsType R) (hn : ∀ g y, ‖U g y‖ = ‖y‖) :
    ∃ (ι : Type) (_ : Fintype ι) (e : OrthonormalBasis ι ℂ (Carrier d)), Separated R U e := by
  obtain ⟨ι,hι,e,he⟩ := gram_basis hR hn
  refine ⟨ι,hι,e,fun F G i j hij => ?_⟩
  have hx (c : ℂ) : c * ⟪F (e i),G (e j)⟫_ℂ + conj c * ⟪G (e i),F (e j)⟫_ℂ = 0 := by
    have hz := he (F + c • G) i j hij
    rw [add_comm]
    simpa only [IntertwiningMap.coe_add, IntertwiningMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he F i j hij,
      he G i j hij, mul_zero, zero_add, add_zero] using hz
  have h₁ := hx 1
  have h₂ := hx Complex.I
  rw [map_one,one_mul,one_mul] at h₁
  rw [Complex.conj_I, neg_mul, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero] at h₂
  have h₃ := h₂.resolve_left Complex.I_ne_zero
  linear_combination h₁ / 2 + h₃ / 2

omit [CompleteSpace W] in
theorem pythagoras {ι : Type} [Fintype ι] (x : ι → W)
    (hx : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℂ = 0) :
    ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), inner_self_eq_norm_sq]
  exact fun j _ hj => hx i j (Ne.symm hj)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
