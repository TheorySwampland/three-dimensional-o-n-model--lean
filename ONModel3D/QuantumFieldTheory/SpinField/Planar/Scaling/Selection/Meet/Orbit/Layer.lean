module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Sample
import Mathlib.Tactic.Abel

/-! Spatial layers of the letter law. The projections and their
increments act on the original test core, with all identities proved
there from finite cylinder refinements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open MeasureTheory Reference Finset
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Tests A E} {S T : Finset Site}

theorem Tests.expand_refine (B : Tests A E) (h : S ⊆ T) (a : (↥S → A) → ℝ) :
    B.expand S a = B.expand T (a ∘ project h) := by
  unfold expand
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) h)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  rw [B.split S T h x,smul_sum]
  exact sum_congr rfl fun y hy => by rw [Function.comp_apply,(mem_filter.mp hy).2]

theorem Tests.expand_sub (B : Tests A E) (S : Finset Site) (a b : (↥S → A) → ℝ) :
    B.expand S a - B.expand S b = B.expand S (a-b) := by
  simp only [expand,Pi.sub_apply,sub_smul,sum_sub_distrib]

namespace Sample

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (Q : Sample B q) (L : Exhaustion)

def localize (S : Finset Site) : E →L[ℝ] E :=
  ∑ x : ↥S → A, (Q.average S x).smulRight (B.word S x)

theorem localize_apply (S : Finset Site) (f : E) : Q.localize S f = Q.projection S f := by
  rw [localize,_root_.sum_apply]
  rfl

theorem localize_norm (S : Finset Site) (f : E) :
    ‖Q.embed (Q.localize S f)‖ ≤ ‖Q.embed f‖ := by
  rw [localize_apply,projection]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_expand]
  exact Q.projection_bound _ _

theorem localize_expand (h : S ⊆ T) (a : (↥S → A) → ℝ) :
    Q.localize T (B.expand S a) = B.expand S a := by
  rw [localize_apply,projection]
  simp_rw [Q.average_expand h]
  exact (B.expand_refine h a).symm

theorem localize_large (h : S ⊆ T) (f : E) :
    Q.localize T (Q.localize S f) = Q.localize S f := by
  rw [Q.localize_apply S]
  exact Q.localize_expand h _

theorem localize_small (h : S ⊆ T) (f : E) :
    Q.localize S (Q.localize T f) = Q.localize S f := by
  have hz (x : ↥S → A) : Q.average S x (f - Q.projection T f) = 0 := by
    have ho : ⟪Q.embed (B.word S x),Q.embed (f - Q.projection T f)⟫ = 0 := by
      rw [B.split S T h x,map_sum,sum_inner]
      apply sum_eq_zero
      intro y _
      rw [Q.word]
      have hr := Q.average_residual T f y
      change (entries q T y)⁻¹ * ⟪mark q (measurable_event T y),
        Q.embed (f - Q.projection T f)⟫ = 0 at hr
      exact (mul_eq_zero.mp hr).resolve_left (inv_ne_zero (Q.positive T y).ne')
    rw [Q.word] at ho
    change (entries q S x)⁻¹ * ⟪mark q (measurable_event S x),
      Q.embed (f - Q.projection T f)⟫ = 0
    rw [ho,mul_zero]
  apply Eq.symm
  rw [← sub_eq_zero,← map_sub,Q.localize_apply T,Q.localize_apply S,projection,Tests.expand]
  exact sum_eq_zero fun x _ => by rw [hz,zero_smul]

def slice : ℕ → E →L[ℝ] E
  | 0 => Q.localize (L.box 0)
  | n+1 => Q.localize (L.box (n+1)) - Q.localize (L.box n)

theorem slice_expand (n : ℕ) (f : E) :
    ∃ a, Q.slice L n f = B.expand (L.box n) a := by
  cases n with
  | zero => exact ⟨_,Q.localize_apply _ _⟩
  | succ n =>
    rw [slice,_root_.sub_apply,localize_apply,localize_apply,projection,projection,
      B.expand_refine (L.increase (Nat.le_succ n)),B.expand_sub]
    exact ⟨_,rfl⟩

theorem sum_slice (n : ℕ) (f : E) :
    ∑ j ∈ range (n+1), Q.slice L j f = Q.localize (L.box n) f := by
  induction n with
  | zero => rw [sum_range_one]; rfl
  | succ n ih =>
    rw [sum_range_succ,ih,slice,_root_.sub_apply]
    abel

theorem slice_localize (n j : ℕ) (f : E) :
    Q.slice L j (Q.localize (L.box n) f) = if j ≤ n then Q.slice L j f else 0 := by
  cases j with
  | zero =>
    rw [ite_eq_left (Nat.zero_le _),slice,Q.localize_small (L.increase (Nat.zero_le n))]
  | succ j =>
    rw [slice,_root_.sub_apply,_root_.sub_apply]
    by_cases h : j+1 ≤ n
    · rw [ite_eq_left h,Q.localize_small (L.increase h),
        Q.localize_small (L.increase ((Nat.le_succ j).trans h))]
    have hk := Nat.le_of_lt_succ (lt_of_not_ge h)
    rw [ite_eq_right h,Q.localize_large (L.increase (hk.trans (Nat.le_succ j))),
      Q.localize_large (L.increase hk),sub_self]

theorem slice_residual (n j : ℕ) (f : E) :
    Q.slice L j (f - Q.localize (L.box n) f) = if j ≤ n then 0 else Q.slice L j f := by
  rw [map_sub,Q.slice_localize]
  split <;> simp

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
