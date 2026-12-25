module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Multiaffine functions with nonnegative coefficients and the Rayleigh inequality,
reconnect/exchange.md. The quotient of the two parts of such a function in one
variable decreases in every other variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable

open Finset

variable {L : Type} [DecidableEq L] {f : Finset L → ℝ} {x y : L → ℝ} {a b : L}

/-- The part of the multiaffine function with coefficients `f` which contains the
variables `T` and is read in the variables `R`. -/
def slice (f : Finset L → ℝ) (R T : Finset L) (x : L → ℝ) : ℝ :=
  ∑ S ∈ R.powerset, f (S ∪ T) * ∏ l ∈ S, x l

theorem slice_nonneg (hf : 0 ≤ f) (hx : ∀ l, 0 < x l) (R T : Finset L) : 0 ≤ slice f R T x :=
  sum_nonneg fun _ _ => mul_nonneg (hf _) (prod_nonneg fun l _ => (hx l).le)

theorem slice_pos (hf : 0 ≤ f) (hx : ∀ l, 0 < x l) {R T S : Finset L} (hS : S ⊆ R)
    (h : 0 < f (S ∪ T)) : 0 < slice f R T x :=
  sum_pos' (fun _ _ => mul_nonneg (hf _) (prod_nonneg fun l _ => (hx l).le))
    ⟨S, mem_powerset.mpr hS, mul_pos h (prod_pos fun l _ => hx l)⟩

theorem slice_insert (f : Finset L → ℝ) {R : Finset L} (T : Finset L) (x : L → ℝ) (hb : b ∉ R) :
    slice f (insert b R) T x = slice f R T x + x b * slice f R (insert b T) x := by
  rw [slice, sum_powerset_insert hb, slice, slice, mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert fun h => hb (mem_powerset.mp hS h), insert_union, union_insert]
  ring

theorem slice_update (f : Finset L → ℝ) {R : Finset L} (T : Finset L) (x : L → ℝ) (t : ℝ)
    (hb : b ∉ R) : slice f R T (Function.update x b t) = slice f R T x := by
  refine sum_congr rfl fun S hS => congrArg _ (prod_congr rfl fun l hl => ?_)
  exact Function.update_of_ne (by rintro rfl; exact hb (mem_powerset.mp hS hl)) _ _

variable [Fintype L]

/-- The Rayleigh inequality of two variables at every positive point. -/
def Rayleigh (f : Finset L → ℝ) : Prop :=
  ∀ (a b : L) (x : L → ℝ), a ≠ b → (∀ l, 0 < x l) →
    slice f (univ \ {a, b}) {a, b} x * slice f (univ \ {a, b}) ∅ x ≤
      slice f (univ \ {a, b}) {a} x * slice f (univ \ {a, b}) {b} x

theorem erase_eq (h : a ≠ b) : (univ : Finset L).erase a = insert b (univ \ {a, b}) := by
  ext l
  simp only [mem_erase, mem_univ, and_true, mem_insert, mem_sdiff, mem_singleton, true_and]
  grind

theorem Rayleigh.step (hf : Rayleigh f) (hx : ∀ l, 0 < x l) {t : ℝ} (ht : x b ≤ t) :
    slice f (univ.erase a) {a} (Function.update x b t) * slice f (univ.erase a) ∅ x ≤
      slice f (univ.erase a) {a} x * slice f (univ.erase a) ∅ (Function.update x b t) := by
  by_cases h : a = b
  · subst h
    rw [slice_update _ _ _ _ (notMem_erase _ _), slice_update _ _ _ _ (notMem_erase _ _)]
  have hb : b ∉ (univ \ {a, b} : Finset L) := by simp
  have hr := hf a b x h hx
  rw [erase_eq h]
  simp only [slice_insert _ _ _ hb, slice_update _ _ _ _ hb, Function.update_self]
  rw [show insert b {a} = ({a, b} : Finset L) from pair_comm b a,
    show insert b ∅ = ({b} : Finset L) from rfl]
  nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht)]

/-- The quotient of the two parts decreases in the other variables. -/
theorem Rayleigh.mono (hf : Rayleigh f) (h0 : 0 ≤ f) (hx : ∀ l, 0 < x l) (hy : x ≤ y)
    {S : Finset L} (hS : a ∉ S) (hp : 0 < f S) :
    slice f (univ.erase a) {a} y * slice f (univ.erase a) ∅ x ≤
      slice f (univ.erase a) {a} x * slice f (univ.erase a) ∅ y := by
  have hK (K : Finset L) :
      slice f (univ.erase a) {a} (K.piecewise y x) * slice f (univ.erase a) ∅ x ≤
        slice f (univ.erase a) {a} x * slice f (univ.erase a) ∅ (K.piecewise y x) := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert b K hb ih =>
      have hz (l) : 0 < K.piecewise y x l := by
        by_cases h : l ∈ K
        · simpa [h] using (hx l).trans_le (hy l)
        · simpa [h] using hx l
      have hs := hf.step (a := a) (b := b) hz (t := y b) (by simpa [hb] using hy b)
      rw [← piecewise_insert] at hs
      have hq : 0 < slice f (univ.erase a) ∅ (K.piecewise y x) :=
        slice_pos h0 hz (S := S) (fun l hl => mem_erase.mpr ⟨fun h => hS (h ▸ hl), mem_univ _⟩)
          (by simpa using hp)
      have hw : 0 ≤ slice f (univ.erase a) ∅ ((insert b K).piecewise y x) := by
        refine slice_nonneg h0 (fun l => ?_) _ _
        by_cases h : l ∈ insert b K
        · simpa only [piecewise_eq_of_mem _ _ _ h] using (hx l).trans_le (hy l)
        · simpa only [piecewise_eq_of_notMem _ _ _ h] using hx l
      refine le_of_mul_le_mul_left ?_ hq
      have h1 := mul_le_mul_of_nonneg_right hs (slice_nonneg h0 hx (univ.erase a) ∅)
      have h2 := mul_le_mul_of_nonneg_right ih hw
      linarith only [h1, h2]
  simpa using hK univ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable
end
