module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Uniform
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

/-! Recover the unordered active-set cost. Every subset has a
factorial number of orderings, and tuples with repeated entries
give nonnegative additional terms in the sampling estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open Finset MeasureTheory

variable {X : Type} [DecidableEq X] [Fintype X] {k : ℕ}

omit [Fintype X] in
private theorem enumeration (s : Finset X) (e : Fin k ≃ ↥s) :
    univ.image (fun i => (e i).val) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  intro hx
  exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem sum_of_orders (A : Finset X) (f : (Fin k → X) → ℝ) (g : Finset X → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (h : ∀ s ∈ A.powersetCard k, ∀ e : Fin k ≃ ↥s, f (fun i => (e i).val) = g s) :
    (k.factorial:ℝ) * (∑ s ∈ A.powersetCard k, g s) ≤ ∑ x, f x := by
  let S := ↥(A.powersetCard k)
  let e (s : S) := (Finset.equivFinOfCardEq (mem_powersetCard.mp s.property).2).symm
  let R := S × Equiv.Perm (Fin k)
  let p (z : R) (i : Fin k) := (e z.1 (z.2 i)).val
  have he (z : R) : univ.image (p z) = z.1.val := enumeration _ (z.2.trans (e z.1))
  have hp : Function.Injective p := by
    rintro ⟨s,a⟩ ⟨t,b⟩ hab
    have hst : s = t := Subtype.ext ((he (s,a)).symm.trans
      ((congrArg (fun x => univ.image x) hab).trans (he (t,b))))
    subst t
    exact Prod.ext rfl (Equiv.ext fun i => (e s).injective (Subtype.ext (congrFun hab i)))
  calc
    _ = ∑ z : R, f (p z) := by
      rw [Fintype.sum_prod_type,← Finset.sum_coe_sort _ g,Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hz (a : Equiv.Perm (Fin k)) : f (p (s,a)) = g s.val :=
        h s.val s.property (a.trans (e s))
      simp only [hz,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    _ = ∑ x ∈ univ.image p, f x := (sum_image hp.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
    {δ : X → X → ℝ} {K α : ℝ} {d : Finset X → X → ℝ}

theorem subsets (h : Cubic (uniform X) δ K) (hK : 0 ≤ K) (hα : 0 ≤ α) (hu : 2*α < 3)
    (hd : ∀ s i, i ∈ s → 0 ≤ d s i ∧
      (1 ≤ d s i ∨ ∃ j ∈ s, j ≠ i ∧ d s i = δ i j)) (A : Finset X) (k : ℕ) :
    (∑ s ∈ A.powersetCard k, ((Fintype.card X:ℝ)⁻¹)^k * ∏ i ∈ s, (d s i)^(-α)) ≤
      rate K α ^ k * (k.factorial:ℝ)^(α/3-1) := by
  let D (x : Fin k → X) (i : Fin k) := d (univ.image x) (x i)
  have hD : Linked δ D := by
    intro x i
    obtain ⟨h₁,h₂⟩ := hd (univ.image x) (x i) (mem_image_of_mem _ (mem_univ _))
    refine ⟨h₁,h₂.imp_right ?_⟩
    rintro ⟨z,hz,hi,he⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨j,fun hj => hi (congrArg x hj),he⟩
  rw [Real.rpow_sub (by positivity : 0 < (k.factorial:ℝ)),Real.rpow_one,← mul_div_assoc,
    le_div_iff₀' (by positivity)]
  have ht := ordered h hK hα hu hD
  rw [Fintype.card_fin] at ht
  refine le_trans (sum_of_orders A _ _ ?_ ?_) ht
  · exact fun x => mul_nonneg (by positivity)
      (prod_nonneg fun i _ => Real.rpow_nonneg (hD x i).1 _)
  intro s _ e
  simp only [D,enumeration s e]
  exact congrArg (((Fintype.card X:ℝ)⁻¹)^k * ·) ((Fintype.prod_equiv e _
    (fun j => (d s j.val)^(-α)) (fun _ => rfl)).trans
      (Finset.prod_coe_sort s (fun i => (d s i)^(-α))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
