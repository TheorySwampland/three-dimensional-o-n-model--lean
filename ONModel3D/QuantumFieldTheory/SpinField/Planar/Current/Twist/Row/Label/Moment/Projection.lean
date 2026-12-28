module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Cost
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Positivity

/-! Independent finite position sums. Every distinct occurrence in a
retained word costs at most the largest atom of a single position.
Repeated values of the position function are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open Finset

variable {A α I : Type} [Fintype A] [Fintype α]
    {w : A → α → ℝ} {c : ℝ} {n : ℕ} {i : Fin n → A}

def volume (w : A → α → ℝ) (f : A → α) := ∏ a, w a (f a)

omit [Fintype α] in
theorem volume_nonneg (hw : ∀ a x, 0 ≤ w a x) (f : A → α) :
    0 ≤ volume w f := prod_nonneg fun _ _ => hw _ _

open Classical in
private def fixed (i : Fin n → A) (z : Fin n → α) (w : A → α → ℝ) (a : A) (x : α) :=
  if ∀ j, i j = a → x = z j then w a x else 0

omit [Fintype α] in
open Classical in
private theorem fixed_mass (i : Fin n → A) (z : Fin n → α) (w : A → α → ℝ) (f : A → α) :
    volume (fixed i z w) f = if f ∘ i = z then volume w f else 0 := by
  by_cases he : f ∘ i = z
  · rw [ite_eq_left he]
    refine prod_congr rfl fun a _ => ite_eq_left ?_
    intro j hj
    rw [← hj]
    exact congrFun he j
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ (i j)) (ite_eq_right fun h => hj (h j rfl))

variable [DecidableEq A]

private theorem fixed_sum (hw : ∀ a x, 0 ≤ w a x)
    (hs : ∀ a, (∑ x, w a x) ≤ 1) (hc : ∀ a x, w a x ≤ c)
    (hi : Function.Injective i) (z : Fin n → α) :
    (∑ f, volume (fixed i z w) f) ≤ c^n := by
  classical
  let u (a : A) := ∑ x, fixed i z w a x
  have hn (a x) : 0 ≤ fixed i z w a x := by
    unfold fixed
    split
    · exact hw _ _
    exact le_rfl
  have h₀ (a) : 0 ≤ u a := sum_nonneg fun x _ => hn _ x
  have h₁ (a) : u a ≤ 1 := by
    refine le_trans (sum_le_sum fun x _ => ?_) (hs a)
    unfold fixed
    split
    · exact le_rfl
    exact hw _ _
  have h₂ (j : Fin n) : u (i j) ≤ c := by
    unfold u
    rw [sum_eq_single_of_mem (z j) (mem_univ _)]
    · refine le_trans ?_ (hc (i j) (z j))
      unfold fixed
      split
      · exact le_rfl
      exact hw _ _
    exact fun x _ hx => ite_eq_right fun h => hx (h j rfl)
  unfold volume
  rw [← Fintype.prod_sum (fixed i z w)]
  calc
    (∏ a, u a) ≤ ∏ a ∈ univ.image i, u a :=
      prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun a _ => h₀ a) (fun a _ _ => h₁ a)
    _ = ∏ j, u (i j) := prod_image hi.injOn
    _ ≤ ∏ _ : Fin n, c := prod_le_prod₀ (fun _ _ => h₀ _) (fun j _ => h₂ j)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem project (hw : ∀ a x, 0 ≤ w a x) (hs : ∀ a, (∑ x, w a x) ≤ 1)
    (hc : ∀ a x, w a x ≤ c) (hi : Function.Injective i)
    (F : (Fin n → α) → ℝ) (hF : ∀ z, 0 ≤ F z) :
    (∑ f, volume w f * F (f ∘ i)) ≤ c^n * ∑ z, F z := by
  classical
  calc
    _ = ∑ f, ∑ z, volume (fixed i z w) f * F z := by
      refine sum_congr rfl fun f _ => ?_
      simp [fixed_mass,ite_mul]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (fixed_sum hw hs hc hi z) (hF z)

theorem project_list (hw : ∀ a x, 0 ≤ w a x) (hs : ∀ a, (∑ x, w a x) ≤ 1)
    (hc : ∀ a x, w a x ≤ c) (P : α → I) (F : List I → ℝ) (hF : ∀ L, 0 ≤ F L)
    (L : List A) (hL : L.Nodup) :
    (∑ f, volume w f * F (L.map (P ∘ f))) ≤
      c^L.length * ∑ z : Fin L.length → α, F (List.ofFn (P ∘ z)) := by
  have hi : Function.Injective L.get := List.nodup_iff_injective_get.mp hL
  refine le_trans (le_of_eq ?_) (project hw hs hc hi (fun z => F (List.ofFn (P ∘ z)))
    fun _ => hF _)
  exact sum_congr rfl fun f _ => by
    rw [← Function.comp_assoc, ← List.map_ofFn,List.ofFn_get]

variable [DecidableEq I] {F : List I → ℝ} {V R : List I} {K : ℝ}

/-- Sum the weights of all ordered subwords of at most four labels.
The permutation count may overcount a given word. -/
def hull (F : List I → ℝ) (V : List I) :=
  ∑ L ∈ V.permutations.toFinset, ∑ j ∈ range 5, F (L.take j)

theorem hull_nonneg (hF : ∀ L, 0 ≤ F L) (V : List I) : 0 ≤ hull F V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hF _

theorem hull_ge (hF : ∀ L, 0 ≤ F L) (h : Stock V R) (hr : R.length ≤ 4) :
    F R ≤ hull F V := by
  obtain ⟨T,ht⟩ := h
  have hm := List.mem_toFinset.mpr (List.mem_permutations.mpr ht.symm)
  refine le_trans ?_ (single_le_sum (f := fun L => ∑ j ∈ range 5, F (L.take j))
    (fun _ _ => sum_nonneg fun _ _ => hF _) hm)
  exact le_trans (le_of_eq (congrArg F List.take_append_length.symm))
    (single_le_sum (f := fun j => F ((R++T).take j)) (fun _ _ => hF _)
      (mem_range.mpr (by omega)))

omit [Fintype A] in
theorem hull_map (hF : ∀ L, 0 ≤ F L) (L : List A) (f : A → I) :
    hull F (L.map f) ≤
      ∑ R ∈ L.permutations.toFinset, ∑ j ∈ range 5, F ((R.take j).map f) := by
  rw [hull,← List.map_permutations,List.toFinset_map]
  simp only [List.map_take]
  exact sum_image_le_of_nonneg (f := fun T : List I => ∑ j ∈ range 5, F (T.take j))
    fun _ _ => sum_nonneg fun _ _ => hF _

theorem project_hull (hw : ∀ a x, 0 ≤ w a x) (hs : ∀ a, (∑ x, w a x) ≤ 1)
    (hc : ∀ a x, w a x ≤ c) (P : α → I) (hF : ∀ L, 0 ≤ F L)
    (L : List A) (hL : L.Nodup) (hk : 0 ≤ K)
    (h : ∀ k : ℕ, k ≤ 4 → c^k * (∑ z : Fin k → α, F (List.ofFn (P ∘ z))) ≤ K) :
    (∑ f, volume w f * hull F (L.map (P ∘ f))) ≤ L.length.factorial * (5*K) := by
  refine le_trans (sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (hull_map hF L (P ∘ f)) (volume_nonneg hw f)) ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hp : (L.permutations.toFinset.card:ℝ) ≤ L.length.factorial := by
    rw [← List.length_permutations]
    exact Nat.cast_le.mpr (List.toFinset_card_le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 5*K))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun R hR => ?_
  have hr := (List.mem_permutations.mp (List.mem_toFinset.mp hR)).nodup_iff.mpr hL
  rw [sum_comm]
  have hh (j : ℕ) (hj : j ∈ range 5) :
      (∑ f, volume w f * F ((R.take j).map (P ∘ f))) ≤ K := by
    refine (project_list hw hs hc P F hF _ (hr.sublist (List.take_sublist _ _))).trans (h _ ?_)
    rw [List.length_take]
    have := mem_range.mp hj
    omega
  simpa only [nsmul_eq_mul,card_range,Nat.cast_ofNat] using sum_le_card_nsmul _ _ _ hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
