module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Definition
import Mathlib.Tactic.Ring

/-! An injective family of placements spreads the magnetic sites
over a positive volume. The order in the normalization on the two
sides differs by the number of fixed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

variable {n p M N R : ℕ} {D : Type} {y : Fin p → LatticeBond}
    {F : D → LatticeBond → LatticeBond} {d : ℝ}

abbrev Arrangement (D : Type) (M R n : ℕ) := D × ↥(positions (Fin n) M R)

def place (F : D → LatticeBond → LatticeBond) (y : Fin p → LatticeBond)
    (w : Arrangement D M R n) : Fin n ⊕ Fin p → LatticeBond :=
  F w.1 ∘ Sum.elim w.2.val y

theorem place_injective (hy : Function.Injective (fun j => F j ∘ y))
    (hf : ∀ j, Function.Injective (F j)) :
    Function.Injective (place (M := M) (R := R) (n := n) F y) := by
  rintro ⟨j,x⟩ ⟨l,z⟩ h
  have e : j = l := hy (funext fun i => congrFun h (.inr i))
  subst l
  exact congrArg (Prod.mk j) (Subtype.ext (funext fun i => hf j (congrFun h (.inl i))))

theorem place_mem (hy : ∀ i, y i ∈ domain M R)
    (hf : ∀ j, ∀ x ∈ domain M R, F j x ∈ domain N R)
    (w : Arrangement D M R n) :
    place F y w ∈ positions (Fin n ⊕ Fin p) N R := by
  refine Fintype.mem_piFinset.mpr ?_
  rintro (i|i)
  · exact hf _ _ (Fintype.mem_piFinset.mp w.2.property i)
  exact hf _ _ (hy i)

theorem place_mass [Fintype D] (hR : 0 < R)
    (hd : ((d * R)^3)^p ≤ (Fintype.card D : ℝ))
    (hy : Function.Injective (fun j => F j ∘ y)) (hf : ∀ j, Function.Injective (F j))
    (hm : ∀ w : Arrangement D M R n, place F y w ∈ positions (Fin n ⊕ Fin p) N R)
    {U : (Fin n → LatticeBond) → ℝ} {V : (Fin n ⊕ Fin p → LatticeBond) → ℝ}
    (hu : ∀ x, 0 ≤ U x) (hv : ∀ x, 0 ≤ V x)
    (h : ∀ w : Arrangement D M R n, U w.2.val ≤ V (place F y w)) :
    (d^3)^p * mass M R U ≤ mass N R V := by
  classical
  have hb : (∑ w : Arrangement D M R n, U w.2.val) ≤
      ∑ z ∈ positions (Fin n ⊕ Fin p) N R, V z :=
    Finset.sum_le_sum_of_injOn (place F y) (place_injective hy hf).injOn
      (Finset.image_subset_iff.mpr fun w _ => hm w) (fun w _ => h w) (fun z _ _ => hv z)
  simp only [Fintype.sum_prod_type] at hb
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_coe_sort (positions (Fin n) M R) U] at hb
  have hk : 0 < ((R:ℝ)^3)^n := by positivity
  simp only [mass,Fintype.card_sum,Fintype.card_fin]
  rw [le_div_iff₀ (by positivity),pow_add,mul_assoc,← mul_assoc (_ / _),
    div_mul_cancel₀ _ hk.ne']
  refine le_trans ?_ hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun x _ => hu x))
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
end
