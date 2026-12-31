module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Extract

/-! Read one period at a time. Each residue class has its own critical polynomial and all noncritical contributions stay separated after interlacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {p : ℕ} {S : Set ℝ} {E : Type} [AddCommGroup E]

def stride (p r : ℕ) (x : ℕ → E) (n : ℕ) := x (r + p*n)

def mask (p r : ℕ) (x : ℕ → ℝ) (n : ℕ) := if n%p = r then x (n/p) else 0

theorem difference_mask (hp : 0 < p) (r : ℕ) (a : ℝ) (x : ℕ → ℝ) :
    difference p a (mask p r x) = mask p r (difference 1 a x) := by
  funext n
  simp only [difference,mask,Nat.add_div_right _ hp,Nat.add_mod_right]
  split <;> simp

theorem Modes.masked {x : ℕ → ℝ} (h : Modes 1 S x) (hp : 0 < p) (r : ℕ) :
    Modes p S (mask p r x) := by
  induction h with
  | @small x hx =>
    apply Modes.small
    have hd : Tendsto (fun n : ℕ => n/p) atTop atTop := by
      apply tendsto_atTop.2
      intro m
      filter_upwards [eventually_ge_atTop (m*p)] with n hn using (Nat.le_div_iff_mul_le hp).mpr hn
    have ht := (hx.comp hd).norm
    rw [norm_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    change ‖mask p r x n‖ ≤ ‖x (n/p)‖
    unfold mask
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  | @lift x a ha _ ih =>
    apply Modes.lift ha
    rw [difference_mask hp]
    exact ih

theorem modes_stride {x : ℕ → ℝ} (hp : 0 < p)
    (h : ∀ r < p, Modes 1 S (stride p r x)) : Modes p S x := by
  have he : x = fun n => ∑ r ∈ Finset.range p, mask p r (stride p r x) n := by
    funext n
    rw [sum_eq_single_of_mem (n%p) (mem_range.mpr (Nat.mod_lt n hp))]
    · rw [mask,ite_eq_left rfl,stride,Nat.mod_add_div]
    intro k _ hk
    rw [mask,ite_eq_right hk.symm]
  rw [he]
  exact modes_sum _ _ fun r hr => (h r (mem_range.mp hr)).masked hp r

theorem stride_delta (x : ℕ → E) (p r d : ℕ) :
    (delta 1)^[d] (stride p r x) = stride p r ((delta p)^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext n
    simp only [delta,stride,Nat.mul_succ,add_assoc]

theorem polynomial_stride {x : ℕ → E} (hp : 0 < p)
    (h : ∀ r < p, Polynomial 1 (stride p r x)) : Polynomial p x := by
  choose d hd using fun i : Fin p => h i.val i.isLt
  let m := univ.sup d
  refine ⟨m,funext fun n => ?_⟩
  let i : Fin p := ⟨n%p,Nat.mod_lt n hp⟩
  have hm : d i ≤ m := le_sup (f := d) (mem_univ i)
  have he : (delta 1)^[m] (stride p i.val x) = 0 := by
    rw [← Nat.sub_add_cancel hm,Function.iterate_add_apply,hd,delta_zero]
  rw [stride_delta] at he
  have hv := congrFun he (n/p)
  change (delta p)^[m] x (n%p + p*(n/p)) = 0 at hv
  rw [Nat.mod_add_div] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
