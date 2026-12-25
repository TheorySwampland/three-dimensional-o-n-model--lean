module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Tree
public import Mathlib.MeasureTheory.Integral.Marginal

/-! The integral of the sum over trees over the places of all points but one,
non-gaussianity/plateau/prism.md. Every tree is integrated from its leaves to the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset MeasureTheory
open scoped ENNReal

variable {V X : Type*} [DecidableEq V] [MeasurableSpace X] {κ : X → X → ℝ≥0∞}
  {μ : V → Measure X} [∀ v, SigmaFinite (μ v)] {K : V → ℝ≥0∞}

/-- The trees of the places `x`. -/
def planted (κ : X → X → ℝ≥0∞) (n : ℕ) (A : Finset V) (x : V → X) : ℝ≥0∞ :=
  trees (fun a b => κ (x a) (x b)) n A

omit [DecidableEq V] in
theorem measurable_edge (hκ : Measurable (Function.uncurry κ)) (a b : V) :
    Measurable fun x : V → X => κ (x a) (x b) := by
  have h : Measurable fun x : V → X => (x a, x b) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  exact hκ.comp h

theorem measurable_planted (hκ : Measurable (Function.uncurry κ)) (n : ℕ) (A : Finset V) :
    Measurable (planted κ n A) := by
  induction n generalizing A with
  | zero => exact measurable_const
  | succ n ih =>
    have hk (a b : V) := measurable_edge (V := V) hκ a b
    exact (ih A).add (Finset.measurable_fun_sum _ fun B _ => Finset.measurable_fun_sum _ fun a _ =>
      Finset.measurable_fun_sum _ fun b _ => ((ih B).mul (hk a b)).mul (ih _))

omit [MeasurableSpace X] in
theorem planted_congr {n : ℕ} {A : Finset V} {x y : V → X} (h : ∀ a ∈ A, x a = y a) :
    planted κ n A x = planted κ n A y :=
  trees_congr (fun a ha b hb => by rw [h a ha, h b hb]) n

omit [∀ v, SigmaFinite (μ v)] in
/-- A factor which does not see the integrated places. -/
theorem lmarginal_mul_left {s : Finset V} {f g : (V → X) → ℝ≥0∞}
    (hf : ∀ x y, (∀ v ∉ s, x v = y v) → f x = f y) (hg : Measurable g) (x : V → X) :
    (∫⋯∫⁻_s, (fun y => f y * g y) ∂μ) x = f x * (∫⋯∫⁻_s, g ∂μ) x := by
  rw [lmarginal, lmarginal]
  refine Eq.trans (lintegral_congr fun y => ?_)
    (lintegral_const_mul (f x) (hg.comp measurable_updateFinset))
  rw [hf (Function.updateFinset x s y) x fun v hv => by simp [Function.updateFinset, hv]]

/-- One edge to a root which is integrated as well. -/
theorem edge_le (hκ : Measurable (Function.uncurry κ)) (hK : ∀ v X, ∫⁻ y, κ X y ∂μ v ≤ K v)
    {n : ℕ} {C : Finset V} {M : ℝ≥0∞} {a b : V} (ha : a ∉ C) (hb : b ∈ C)
    (h : ∀ x, (∫⋯∫⁻_C.erase b, planted κ n C ∂μ) x ≤ M) (x : V → X) :
    (∫⋯∫⁻_C, (fun y => κ (y a) (y b) * planted κ n C y) ∂μ) x ≤ K b * M := by
  have hk := measurable_edge (V := V) hκ a b
  have hm := measurable_planted (V := V) hκ n C
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have hi := lmarginal_insert (μ := μ) (fun y => κ (y a) (y b) * planted κ n C y) (hk.mul hm)
    (notMem_erase b C) x
  rw [insert_erase hb] at hi
  rw [hi]
  calc _ ≤ ∫⁻ z, κ (x a) z * M ∂μ b := by
        refine lintegral_mono fun z => ?_
        rw [lmarginal_mul_left (f := fun y => κ (y a) (y b)) (fun x y hx => by
          rw [hx a fun h => ha (mem_of_mem_erase h), hx b (notMem_erase b C)]) hm]
        rw [Function.update_of_ne hab, Function.update_self]
        exact mul_le_mul_right (h _) _
    _ ≤ _ := by
        have h1 : Measurable fun z => κ (x a) z := hκ.comp measurable_prodMk_left
        rw [lintegral_mul_const _ h1]
        exact mul_le_mul_left (hK b _) _

/-- The integral over all places but one. -/
theorem planted_le (hκ : Measurable (Function.uncurry κ)) (hs : ∀ x y, κ x y = κ y x)
    (hK : ∀ v X, ∫⁻ y, κ X y ∂μ v ≤ K v) (n : ℕ) {A : Finset V} {r : V} (hr : r ∈ A)
    (x : V → X) :
    (∫⋯∫⁻_A.erase r, planted κ n A ∂μ) x ≤ count n A * ∏ v ∈ A.erase r, K v := by
  induction n generalizing A r x with
  | zero =>
    by_cases hA : A.card ≤ 1
    · have : A.erase r = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem hr]; omega
      rw [this, lmarginal_empty]
      simp [planted, trees, count, hA]
    · have : planted κ 0 A = fun _ => 0 := by funext y; simp [planted, trees, hA]
      rw [this]
      simp [lmarginal]
  | succ n ih =>
    have hk (a b : V) := measurable_edge (V := V) hκ a b
    have hm (B : Finset V) := measurable_planted (V := V) hκ n B
    -- one join, with the root in the first part
    have key {B C : Finset V} (hBC : Disjoint B C) {a b r : V} (hr : r ∈ B) (ha : a ∈ B)
        (hb : b ∈ C) (x : V → X) :
        (∫⋯∫⁻_B.erase r ∪ C, (fun y => planted κ n B y * (κ (y a) (y b) * planted κ n C y)) ∂μ) x ≤
          (count n B * count n C : ℕ) * ∏ v ∈ B.erase r ∪ C, K v := by
      have hd : Disjoint (B.erase r) C := hBC.mono_left (erase_subset _ _)
      have ha' : a ∉ C := disjoint_left.mp hBC ha
      rw [congrFun (lmarginal_union μ (fun y => planted κ n B y * (κ (y a) (y b) * planted κ n C y))
        ((hm B).mul ((hk a b).mul (hm C))) hd) x, prod_union hd]
      have h1 (y : V → X) : (∫⋯∫⁻_C, (fun y => planted κ n B y * (κ (y a) (y b) * planted κ n C y))
          ∂μ) y ≤ (count n C * ∏ v ∈ C, K v) * planted κ n B y := by
        rw [lmarginal_mul_left (f := planted κ n B) (g := fun y => κ (y a) (y b) * planted κ n C y)
          (fun x y hx => planted_congr fun v hv => hx v (disjoint_left.mp hBC hv))
          ((hk a b).mul (hm C)), mul_comm]
        refine mul_le_mul_left ((edge_le hκ hK ha' hb (fun z => ih hb z) y).trans_eq ?_) _
        rw [← mul_prod_erase C K hb]
        ring
      refine (lmarginal_mono h1 x).trans ?_
      rw [lmarginal_mul_left (fun _ _ _ => rfl) (hm B)]
      refine (mul_le_mul_right (ih hr x) _).trans_eq ?_
      push_cast
      ring
    have hexp : planted κ (n + 1) A = fun y => planted κ n A y + ∑ B ∈ A.powerset, ∑ a ∈ B,
        ∑ b ∈ A \ B, planted κ n B y * (κ (y a) (y b) * planted κ n (A \ B) y) := by
      funext y
      simp only [planted, trees, mul_assoc]
    have hmt (B : Finset V) (a b : V) : Measurable fun y => planted κ n B y *
      (κ (y a) (y b) * planted κ n (A \ B) y) := (hm B).mul ((hk a b).mul (hm _))
    have hsum {ι : Type _} (s : Finset ι) (f : ι → (V → X) → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
        (t : Finset V) (x : V → X) : (∫⋯∫⁻_t, (fun y => ∑ i ∈ s, f i y) ∂μ) x =
          ∑ i ∈ s, (∫⋯∫⁻_t, f i ∂μ) x := by
      simp only [lmarginal]
      exact lintegral_finsetSum _ fun i _ => (hf i).comp measurable_updateFinset
    have hadd : (∫⋯∫⁻_A.erase r, planted κ (n + 1) A ∂μ) x = (∫⋯∫⁻_A.erase r, planted κ n A ∂μ) x +
        ∑ B ∈ A.powerset, ∑ a ∈ B, ∑ b ∈ A \ B, (∫⋯∫⁻_A.erase r, (fun y => planted κ n B y *
          (κ (y a) (y b) * planted κ n (A \ B) y)) ∂μ) x := by
      rw [hexp]
      have h1 : (∫⋯∫⁻_A.erase r, (fun y => planted κ n A y + ∑ B ∈ A.powerset, ∑ a ∈ B,
          ∑ b ∈ A \ B, planted κ n B y * (κ (y a) (y b) * planted κ n (A \ B) y)) ∂μ) x =
          (∫⋯∫⁻_A.erase r, planted κ n A ∂μ) x + (∫⋯∫⁻_A.erase r, (fun y => ∑ B ∈ A.powerset, ∑ a ∈ B,
          ∑ b ∈ A \ B, planted κ n B y * (κ (y a) (y b) * planted κ n (A \ B) y)) ∂μ) x := by
        simp only [lmarginal]
        exact lintegral_add_left ((hm A).comp measurable_updateFinset) _
      rw [h1, hsum _ _ fun B => Finset.measurable_fun_sum _ fun a _ =>
        Finset.measurable_fun_sum _ fun b _ => hmt B a b]
      refine congrArg _ (sum_congr rfl fun B _ => ?_)
      rw [hsum _ _ fun a => Finset.measurable_fun_sum _ fun b _ => hmt B a b]
      exact sum_congr rfl fun a _ => hsum _ _ (fun b => hmt B a b) _ _
    rw [hadd, show count (n + 1) A = count n A + ∑ B ∈ A.powerset, ∑ a ∈ B, ∑ b ∈ A \ B,
      count n B * count n (A \ B) from by simp [count, trees]]
    push_cast
    rw [add_mul]
    refine add_le_add (ih hr x) ?_
    simp only [sum_mul]
    refine sum_le_sum fun B hB => sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    have hBA := mem_powerset.mp hB
    have hd : Disjoint B (A \ B) := disjoint_sdiff
    by_cases hrB : r ∈ B
    · have he : A.erase r = B.erase r ∪ A \ B := by
        rw [← union_sdiff_of_subset hBA, erase_union_distrib, erase_eq_of_notMem
          (fun h => (mem_sdiff.mp h).2 hrB)]
        simp [union_sdiff_of_subset hBA]
      rw [he]
      exact_mod_cast key hd hrB ha hb x
    · have hrC : r ∈ A \ B := mem_sdiff.mpr ⟨hr, hrB⟩
      have he : A.erase r = (A \ B).erase r ∪ B := by
        conv_lhs => rw [← sdiff_union_of_subset hBA, erase_union_distrib, erase_eq_of_notMem hrB]
      rw [he, show (fun y : V → X => planted κ n B y * (κ (y a) (y b) * planted κ n (A \ B) y)) =
        fun y => planted κ n (A \ B) y * (κ (y b) (y a) * planted κ n B y) from by
          funext y; rw [hs (y a)]; ring, mul_comm (count n B : ℝ≥0∞)]
      exact_mod_cast key hd.symm hrC hb ha x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
