module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Move

/-! # A simultaneous Taylor limit on two cyclic subspaces -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Jet

open Grading.Shift

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {F : Space → Form E} {T U : Module.End ℝ E} {x y : E} {z w : Space} {t : ℝ}

private theorem power (T : Module.End ℝ E) (x : E) (t : ℝ) (n i : ℕ) :
    ((t • T)^n) ((T^i) x) = t^n • (T^(i+n)) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,LinearMap.smul_apply,map_smul,smul_smul,
      ← Nat.add_assoc,pow_succ' T,pow_succ',mul_apply_eq_comp]

theorem advance_power {i j : ℕ}
    (h : HasSum (fun nm : ℕ × ℕ =>
      (nm.1.factorial:ℝ)⁻¹ * ((nm.2.factorial:ℝ)⁻¹ *
        (t^(nm.1+nm.2) * F z ((T^(i+nm.1)) x) ((U^(j+nm.2)) y))))
      (F w ((T^i) x) ((U^j) y))) :
    Advance F z w T U t ((T^i) x) ((U^j) y) := by
  have hp : Tendsto (fun n => (Finset.range n,Finset.range n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_finset_range.prodMk tendsto_finset_range
  have ht := h.comp (tendsto_finsetProd_atTop.comp hp)
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply,Finset.sum_product,trunc,LinearMap.sum_apply,
    map_sum,term,LinearMap.smul_apply,power,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem advance_orbit (h : ∀ i j : ℕ, Advance F z w T U t ((T^i) x) ((U^j) y))
    {b d : E} (hb : b ∈ orbit T x) (hd : d ∈ orbit U y) : Advance F z w T U t b d := by
  refine Submodule.span_induction₂ (p := fun b d _ _ => Advance F z w T U t b d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hd
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact h i j
  · intro b _
    simp [Advance]
  · intro b _
    simp [Advance]
  · intro b d e _ _ _ h₁ h₂
    unfold Advance at *
    simp only [map_add,LinearMap.add_apply]
    exact h₁.add h₂
  · intro b d e _ _ _ h₁ h₂
    unfold Advance at *
    simp only [map_add]
    exact h₁.add h₂
  · intro r b d _ _ h'
    unfold Advance at *
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact h'.const_mul r
  · intro r b d _ _ h'
    unfold Advance at *
    simp only [map_smul,smul_eq_mul]
    exact h'.const_mul r

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
