module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition

/-! # Few starts can pass through a sparse set of missing sites

For a fixed relative word and a fixed height of the start, the site
where the walk meets the layer determines the start. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph freeGraph_jump ordinary ordinary_last_step finish)
open Stress.Fixed.Construction.Displacement
open scoped ENNReal

variable {Λ J X : Finset Site} {o x : Site} {m r R : ℕ}

theorem finish_mem {I : Type} (a : I) (w : List I) : finish a w ∈ a :: w := by
  induction w generalizing a with
  | nil => simp
  | cons j w ih => exact List.mem_cons_of_mem a (ih j)

/-- A walk from above a level to the level or below visits it. -/
theorem crossing {a b : ↥Λ} {w : List ↥Λ} {h : ℤ}
    (hw : ordinary (freeGraph betaChi_pos.le Λ) 1 a b w ≠ 0)
    (ha : h < a.val 0) (hb : b.val 0 ≤ h) : ∃ i ∈ w, i.val 0 = h := by
  have hm : b ∈ w := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons i w =>
      have he : i = a ∧ finish i w = b := by
        by_contra hn
        exact hw (ite_eq_right hn)
      exact he.2 ▸ finish_mem i w
  obtain ⟨u,j,v,rfl,hj,hu,_⟩ := (NonGaussian.Height.first_of_forall
    (hit := fun z : ↥Λ => z.val 0 ≤ h) (good := fun _ => True) hm hb (by simp)).split
  have hne : a ≠ j := by
    rintro rfl
    exact ha.not_ge hj
  obtain ⟨i,hi,hjump⟩ := ordinary_last_step hne hw
  have hi' := not_le.mp (hu i hi)
  refine ⟨j,by simp,le_antisymm hj ?_⟩
  obtain ⟨k,he|he⟩ := freeGraph_jump _ _ hjump
  all_goals
    have hh := congrFun he 0
    simp only [Pi.add_apply,Pi.single_apply] at hh
    split at hh <;> omega

open scoped Classical in
theorem starts (hX : ∀ x ∈ X, 1 ≤ x 0 ∧ x 0 ≤ r) {b : ↥(box m)} (h0 : (0:Site) ∈ box m)
    (hb : ∀ x ∈ X, x 0 + b.val 0 ≤ 0) {w : List ↥(box m)}
    (hw : ordinary (freeGraph betaChi_pos.le (box m)) 1 ⟨0,h0⟩ b w ≠ 0) :
    (X.filter fun x => Open J o R x w).card ≤ r * (missing J o R).card := by
  let pick := fun h : ℤ => if hh : ∃ i ∈ w, i.val 0 = -h then hh.choose.val else 0
  have hp (x) (hx : x ∈ X) : ∃ i ∈ w, i.val 0 = -(x 0) ∧ pick (x 0) = i.val := by
    have hh : ∃ i ∈ w, i.val 0 = -(x 0) := by
      refine crossing hw ?_ ?_
      · change -(x 0) < 0
        have := (hX x hx).1
        omega
      have := hb x hx
      omega
    exact ⟨hh.choose,hh.choose_spec.1,hh.choose_spec.2,dite_eq_left hh⟩
  have hc : ((Icc (1:ℤ) r) ×ˢ missing J o R).card = r * (missing J o R).card := by
    rw [card_product,Int.card_Icc]
    congr 1
    omega
  rw [← hc]
  refine card_le_card_of_injOn (fun x => (x 0,x + pick (x 0))) ?_ ?_
  · intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    obtain ⟨i,hi,he,hq⟩ := hp x hx
    obtain ⟨h₁,h₂⟩ := ho i hi
    refine mem_product.mpr ⟨mem_Icc.mpr (hX x hx),?_⟩
    change x + pick (x 0) ∈ missing J o R
    rw [hq]
    refine mem_filter.mpr ⟨?_,?_,h₁⟩
    · simpa only [add_sub_cancel] using (mem_move (Λ := box R) o (x + i.val - o)).mpr h₂
    rw [Pi.add_apply,he,add_neg_cancel]
  intro x _ y _ he
  have h₁ : x 0 = y 0 := congrArg Prod.fst he
  have h₂ : x + pick (x 0) = y + pick (y 0) := congrArg Prod.snd he
  rw [h₁] at h₂
  exact add_right_cancel h₂

/-- The total inner mass over all starts, for one displacement. -/
theorem inner_sum {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ)
    (hX : ∀ x ∈ X, 1 ≤ x 0 ∧ x 0 ≤ r) (b : ↥(box m)) (h0 : (0:Site) ∈ box m)
    (hb : ∀ x ∈ X, x 0 + b.val 0 ≤ 0) :
    (∑ x ∈ X, inner J o R x ⟨0,h0⟩ b) ≤
      ENNReal.ofReal ((r * (missing J o R).card : ℕ) * twoPoint μ b.val) := by
  classical
  unfold inner
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hl := NonGaussian.Bridge.response_le_twoPoint hμ le_rfl (⟨0,h0⟩ : ↥(box m)) b
  rw [show b.val - (⟨0,h0⟩ : ↥(box m)).val = b.val from sub_zero _] at hl
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal hl) _)
  rw [← NonGaussian.Bridge.ordinary_total _ zero_le_one,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hw : ordinary (freeGraph betaChi_pos.le (box m)) 1 ⟨0,h0⟩ b w = 0
  · simp only [hw,mul_zero,le_refl]
  exact mul_le_mul_left (Nat.cast_le.mpr (starts hX h0 hb hw)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
end
