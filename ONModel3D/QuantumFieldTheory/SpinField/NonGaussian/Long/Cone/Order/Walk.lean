module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark

/-! A path is cut at its marks. One hop follows the path to a site of a window and hands the remaining radii to the next stage. Every path identity below keeps the order of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F H : Reading I} {φ ψ : I → ℝ≥0∞} {Φ Ψ : I → Reading I} {u x : I}

/-- Follow the path from u to a site of the window and read the next stage there. -/
def hop (φ : I → ℝ≥0∞) (Φ : I → Reading I) (u : I) : Reading I :=
  fun r => ∑ y, φ y * act (bare g u y) (Φ y) r

/-- Several windows visited in the given order. -/
def walk (l : List (I → ℝ≥0∞)) (Φ : I → Reading I) : I → Reading I :=
  l.foldr (hop g) Φ

theorem walk_nil (Φ : I → Reading I) : walk g [] Φ = Φ := rfl

theorem walk_cons (φ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (Φ : I → Reading I) :
    walk g (φ :: l) Φ = hop g φ (walk g l Φ) := rfl

theorem walk_append (l m : List (I → ℝ≥0∞)) (Φ : I → Reading I) :
    walk g (l ++ m) Φ = walk g l (walk g m Φ) := List.foldr_append

theorem measurable_hop (φ : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u)) (u : I) :
    Measurable (hop g φ Φ u) :=
  Finset.measurable_fun_sum _ fun y _ => (measurable_act _ (hΦ y)).const_mul _

theorem measurable_walk (l : List (I → ℝ≥0∞)) (hΦ : ∀ u, Measurable (Φ u)) (u : I) :
    Measurable (walk g l Φ u) := by
  induction l generalizing u with
  | nil => exact hΦ u
  | cons φ l ih => exact measurable_hop g φ ih u

theorem hop_mono (hφ : φ ≤ ψ) (hq : 0 ≤ q)
    (h : ∀ y r, 0 ≤ r → r ≤ q → Φ y r ≤ Ψ y r) (u : I) :
    hop g φ Φ u q ≤ hop g ψ Ψ u q :=
  Finset.sum_le_sum fun y _ => mul_le_mul' (hφ y) (Marks.below _ hq (h y))

theorem hop_congr (hq : 0 ≤ q) (h : ∀ y r, 0 ≤ r → r ≤ q → φ y * Φ y r = ψ y * Ψ y r)
    (hΦ : ∀ u, Measurable (Φ u)) (hΨ : ∀ u, Measurable (Ψ u)) (u : I) :
    hop g φ Φ u q = hop g ψ Ψ u q :=
  Finset.sum_congr rfl fun y _ => by
    rw [← act_scale _ (hΦ y),← act_scale _ (hΨ y)]
    exact Marks.congr _ hq (h y)

theorem walk_mono (l : List (I → ℝ≥0∞)) (hq : 0 ≤ q)
    (h : ∀ y r, 0 ≤ r → r ≤ q → Φ y r ≤ Ψ y r) (u : I) :
    walk g l Φ u q ≤ walk g l Ψ u q := by
  induction l generalizing u q with
  | nil => exact h u q hq le_rfl
  | cons φ l ih =>
    exact hop_mono g le_rfl hq (fun y r hr hu => ih hr (fun z s hs ht => h z s hs (ht.trans hu)) y) u

theorem walk_congr (l : List (I → ℝ≥0∞)) (hq : 0 ≤ q)
    (h : ∀ y r, 0 ≤ r → r ≤ q → Φ y r = Ψ y r) (u : I) :
    walk g l Φ u q = walk g l Ψ u q :=
  le_antisymm (walk_mono g l hq (fun y r hr hu => (h y r hr hu).le) u)
    (walk_mono g l hq (fun y r hr hu => (h y r hr hu).ge) u)

theorem hop_add (φ : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u)) (Ψ : I → Reading I) (u : I) :
    hop g φ (fun y r => Φ y r + Ψ y r) u = fun r => hop g φ Φ u r + hop g φ Ψ u r := by
  funext r
  simp only [hop,act_add _ (hΦ _),mul_add,Finset.sum_add_distrib]

theorem walk_add (l : List (I → ℝ≥0∞)) (hΦ : ∀ u, Measurable (Φ u)) (Ψ : I → Reading I) (u : I) :
    walk g l (fun y r => Φ y r + Ψ y r) u = fun r => walk g l Φ u r + walk g l Ψ u r := by
  induction l generalizing u with
  | nil => rfl
  | cons φ l ih =>
    rw [walk_cons,show walk g l (fun y r => Φ y r + Ψ y r) =
      fun y r => walk g l Φ y r + walk g l Ψ y r from funext ih]
    exact hop_add g φ (measurable_walk g l hΦ) _ u

theorem hop_scale (φ : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u)) (c : ℝ≥0∞) (u : I) :
    hop g φ (fun y r => c * Φ y r) u = fun r => c * hop g φ Φ u r := by
  funext r
  simp only [hop,act_scale _ (hΦ _),Finset.mul_sum,mul_left_comm]

theorem walk_scale (l : List (I → ℝ≥0∞)) (hΦ : ∀ u, Measurable (Φ u)) (c : ℝ≥0∞) (u : I) :
    walk g l (fun y r => c * Φ y r) u = fun r => c * walk g l Φ u r := by
  induction l generalizing u with
  | nil => rfl
  | cons φ l ih =>
    rw [walk_cons,show walk g l (fun y r => c * Φ y r) =
      fun y r => c * walk g l Φ y r from funext ih]
    exact hop_scale g φ (measurable_walk g l hΦ) c u

theorem walk_sum {K : Type*} (l : List (I → ℝ≥0∞)) (T : Finset K) {Φ : K → I → Reading I}
    (hΦ : ∀ k u, Measurable (Φ k u)) (u : I) :
    walk g l (fun y r => ∑ k ∈ T, Φ k y r) u = fun r => ∑ k ∈ T, walk g l (Φ k) u r := by
  classical
  induction T using Finset.induction_on generalizing u with
  | empty =>
    simp only [Finset.sum_empty]
    have h := walk_scale g l (Φ := fun _ _ => 0) (fun _ => measurable_const) 0 u
    simpa only [zero_mul] using h
  | insert k T hk ih =>
    simp only [Finset.sum_insert hk]
    rw [walk_add g l (hΦ k) (fun y r => ∑ k ∈ T, Φ k y r) u,ih]

omit [DecidableEq I] [Fintype I] in
theorem word_reverse [DecidableEq I] (a b : I) (w : List I) : bare g b a w.reverse = bare g a b w := by
  cases w with
  | nil => simp [bare]
  | cons i w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨v,j,rfl⟩
    · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [bare,rate,ha,hb]
    · rw [List.concat_eq_append,List.reverse_cons,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.cons_append,bare,bare,Signed.rate_reverse g i j v,
        finish_append,finish_append]
      exact if_congr (and_comm) rfl rfl

omit [Fintype I] in
/-- The two directions of a path have the same action. -/
theorem act_reverse (a b : I) (hF : Measurable F) :
    act (bare g a b) F = act (bare g b a) F := by
  funext r
  rw [act,act,← (List.reverse_involutive.toPerm _).tsum_eq]
  refine tsum_congr fun w => ?_
  change bare g a b w.reverse * integrate w.reverse F r = _
  rw [word_reverse,Signed.integrate_reverse w hF]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
