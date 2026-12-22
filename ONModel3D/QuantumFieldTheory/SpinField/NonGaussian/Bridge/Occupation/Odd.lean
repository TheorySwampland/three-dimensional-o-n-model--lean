module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Second
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label
import Mathlib.Tactic.Abel

/-! The odd-moment upper bound. At unit radii each mark chooses two
legs of one sign. Charge balance leaves the two ordinary ends on the
same side and exactly one extra double charge on the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open MeasureTheory Sector Arm StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [DecidableEq I]

def counts : List I → I → ℕ
  | [] => 0
  | x :: w => double x + counts w

variable [Fintype I]

theorem counts_sum (w : List I) : ∑ i, counts w i = 2 * w.length := by
  induction w with
  | nil => simp [counts]
  | cons x w ih =>
    rw [counts,List.length_cons]
    simp only [Pi.add_apply,Finset.sum_add_distrib,sum_double,ih]
    omega

theorem charge_unit (x : I) : monomial evaluation (unit x) = evaluation x := by
  rw [unit,monomial_single,pow_one]

theorem charge_double (x : I) : monomial evaluation (double x) = evaluation x ^ 2 := by
  rw [double,monomial_mul,charge_unit,sq]

theorem charge_counts (w : List I) : monomial evaluation (counts w) = labels w ^ 2 := by
  induction w with
  | nil => rw [counts,monomial_zero,labels_nil,one_pow]
  | cons x w ih =>
    rw [counts,monomial_mul,charge_double,ih,labels_cons,mul_pow]

variable [Fintype E] (g : Graph I E)

theorem marked_bound_at {r : I → ℝ} (hr : 0 ≤ r)
    (w : List I) (hw : ∀ x ∈ w, r x = 1) (p n : I → ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ X Y : List I, w.Perm (X++Y) →
      (∑ i, p i) + 2 * X.length = (∑ i, n i) + 2 * Y.length →
        base g (p+counts X) (n+counts Y) r ≤ B) :
    marked g w p n r ≤ B := by
  induction w generalizing p n with
  | nil =>
    by_cases he : ∑ i, p i = ∑ i, n i
    · simpa only [marked,counts,add_zero] using h [] [] (.refl _) (by simp [he])
    · rw [marked,unbalanced g he]
      exact hb
  | cons x w ih =>
    have ht (y) (hy : y ∈ w) := hw y (List.mem_cons_of_mem x hy)
    rw [marked_cons g hr,hw x List.mem_cons_self,sub_self,zero_mul,zero_add]
    refine (div_le_iff₀ zero_lt_two).mpr ?_
    rw [mul_two]
    refine add_le_add (ih ht _ _ ?_) (ih ht _ _ ?_)
    · intro X Y hp he
      rw [add_assoc]
      refine h (x::X) Y (hp.cons x) ?_
      simp only [Pi.add_apply,Finset.sum_add_distrib,sum_double,List.length_cons] at he ⊢
      omega
    · intro X Y hp he
      rw [add_assoc]
      refine h X (x::Y) ((hp.cons x).trans (List.perm_middle.symm)) ?_
      simp only [Pi.add_apply,Finset.sum_add_distrib,sum_double,List.length_cons] at he ⊢
      omega

theorem marked_bound (w : List I) (p n : I → ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ X Y : List I, w.Perm (X++Y) →
      (∑ i, p i) + 2 * X.length = (∑ i, n i) + 2 * Y.length →
        base g (p+counts X) (n+counts Y) 1 ≤ B) :
    marked g w p n 1 ≤ B :=
  marked_bound_at g zero_le_one w (fun _ _ => rfl) p n hb h

theorem odd (a b : I) (w : List I) (hw : Odd w.length) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ X Y : List I, w.Perm (X++Y) → X.length + 1 = Y.length →
      XY.fourier g.charge g.coupling
        ((labels X / labels Y)^2 * (evaluation a * evaluation b)) ≤ B) :
    (∫ u, (w.map fun x => time x u).prod ∂law g a b) ≤ B := by
  refine (product_le g a b w).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr ?_)
  rw [moment,active,ContinuousMap.add_apply,zero_add]
  have hz : marked g w (unit b) (unit a) 1 ≤ 0 := by
    refine marked_bound g w _ _ le_rfl fun X Y hp he => ?_
    rw [sum_unit,sum_unit] at he
    have ht := hp.length_eq
    rw [List.length_append] at ht
    obtain ⟨k,hk⟩ := hw
    omega
  refine add_le_of_le_of_nonpos ?_ hz
  refine marked_bound g w _ _ (mul_nonneg hb (vacuum_pos g 1).le) fun X Y hp he => ?_
  simp only [Pi.add_apply,Finset.sum_add_distrib,sum_unit,Pi.zero_apply,Finset.sum_const_zero,
    zero_add] at he
  have ht := h X Y hp (by omega)
  change tagged g 1 _ _ ≤ _
  rw [tagged_eq,residual_one,zero_add,monomial_mul,monomial_mul,charge_unit,charge_unit,
    charge_counts,charge_counts,mul_comm B]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ht) (vacuum_pos _ _).le
  apply congrArg (XY.fourier _ _)
  rw [div_pow]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
