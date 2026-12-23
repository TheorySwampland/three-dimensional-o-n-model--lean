module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Maximum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A symmetric walk stays below its start for `n` steps with mass at most the inverse square root of `n+1`. If a spread of size `h` is reached after `m` steps with a fixed mass, staying below `h` costs only the additional factor `√(m+1)`. The masses of the increments may be smaller than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set
open scoped ENNReal

variable {n a b m : ℕ} {h : ℝ} (μ : Measure ℝ) [SigmaFinite μ]

theorem null_pos [NullSingletonClass μ] {j : ℕ} (hj : 0 < j) (hn : j ≤ n) (c : ℝ) :
    path μ n {x | pos x j = c} = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
  have hs : MeasurableSet {x : Fin (n+1) → ℝ | pos x (j+1) = c} :=
    measurable_pos (j+1) (measurableSet_singleton c)
  rw [← lintegral_indicator_one hs,lintegral_cons μ (measurable_one.indicator hs)]
  rw [lintegral_lintegral_swap]
  · refine (lintegral_congr fun x => ?_).trans lintegral_zero
    have he (t : ℝ) : ({x : Fin (n+1) → ℝ | pos x (j+1) = c}.indicator 1 (Fin.cons t x) : ℝ≥0∞) =
        ({c - pos x j} : Set ℝ).indicator 1 t := by
      simp only [indicator,mem_ofPred_eq,pos_cons,mem_singleton_iff,eq_sub_iff_add_eq,
        Pi.one_apply]
    simp only [he]
    rw [lintegral_indicator_one (measurableSet_singleton _),measure_singleton]
  · have hc : Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Fin.cons_zero] using measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp measurable_snd
    exact ((measurable_one.indicator hs).comp hc).aemeasurable

theorem flat_eq [NullSingletonClass μ] (n : ℕ) : path μ n (flat n) = path μ n (below n 0) := by
  have hu : below n 0 ⊆ flat n := fun x hx j hj hn => (hx j hj hn).le
  apply le_antisymm _ (measure_mono hu)
  have hs : flat n ⊆ below n 0 ∪ ⋃ j ∈ Finset.Icc 1 n, {x | pos x j = 0} := by
    intro x hx
    by_contra hh
    simp only [mem_union,mem_iUnion,Finset.mem_Icc,not_or,not_exists] at hh
    exact hh.1 fun j hj hn => lt_of_le_of_ne (hx j hj hn) (hh.2 j ⟨hj,hn⟩)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  have hz : path μ n (⋃ j ∈ Finset.Icc 1 n, {x | pos x j = 0}) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj =>
      null_pos μ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 0
  rw [hz,add_zero]

theorem below_add (hμ : μ univ ≤ 1) (a b : ℕ) (h : ℝ) :
    path μ (a+b) (below (a+b) h) ≤ path μ a (below a h) := by
  let S : Set (Fin (a+b) → ℝ) := {x | ∀ j, 0 < j → j ≤ a → pos x j < h}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact .iInter fun j => .iInter fun _ => .iInter fun _ =>
      measurableSet_lt (measurable_pos j) measurable_const
  have hs : below (a+b) h ⊆ S := fun x hx j hj hn => hx j hj (hn.trans (Nat.le_add_right _ _))
  refine (measure_mono hs).trans ?_
  rw [path_append μ (A := below a h) (B := univ) hS fun x y => ?_]
  · exact mul_le_of_le_one_right' (path_univ_le μ hμ b)
  · simp only [S,below,mem_ofPred_eq,mem_univ,and_true]
    exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by
      rw [pos_append_left x y hj]

theorem deep_mul_le (a b : ℕ) (h : ℝ) :
    path μ a (deep a h) * path μ b (below b h) ≤ path μ (a+b) (below (a+b) 0) := by
  let S : Set (Fin (a+b) → ℝ) := {x | (∀ j, 0 < j → j ≤ a → pos x j < 0) ∧ pos x a ≤ -h ∧
    ∀ j, 0 < j → j ≤ b → pos x (a+j) - pos x a < h}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    exact (MeasurableSet.iInter fun j => .iInter fun _ => .iInter fun _ =>
      measurableSet_lt (measurable_pos j) measurable_const).inter
      ((measurableSet_le (measurable_pos a) measurable_const).inter
      (.iInter fun j => .iInter fun _ => .iInter fun _ =>
        measurableSet_lt ((measurable_pos _).sub (measurable_pos a)) measurable_const))
  rw [← path_append μ hS fun x y => ?_]
  · refine measure_mono fun x hx j hj hn => ?_
    rcases le_or_gt j a with hl | hl
    · exact hx.1 j hj hl
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl.le
      linarith only [hx.2.1,hx.2.2 i (by omega) (by omega)]
  · simp only [S,deep,below,mem_inter_iff,mem_ofPred_eq,pos_append_right,and_assoc]
    rw [pos_append_left x y le_rfl]
    refine and_congr (forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by
      rw [pos_append_left x y hj]) (and_congr Iff.rfl ?_)
    simp only [add_sub_cancel_left]

variable [NullSingletonClass μ]

theorem peak_sum (hμ : μ.map (fun t => -t) = μ) (h : ℝ) {k : ℕ} (hk : k ≤ n) :
    path μ n (peak n k h) = path μ k (deep k h) * path μ (n-k) (below (n-k) 0) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [peak_measure μ hμ,flat_eq,Nat.add_sub_cancel_left]

theorem below_square (hμ : μ.map (fun t => -t) = μ) (hm : μ univ ≤ 1) (n : ℕ) :
    ((n+1 : ℕ) : ℝ≥0∞) * path μ n (below n 0) ^ 2 ≤ 1 := by
  have hmono {k : ℕ} (hk : k ≤ n) : path μ n (below n 0) ≤ path μ k (below k 0) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact below_add μ hm k b 0
  have hd := measure_biUnion_finset (μ := path μ n) (s := Finset.range (n+1))
    (f := fun k => peak n k 0) (fun i hi j hj hij => ?_) (fun k _ => measurable_peak n k 0)
  · refine le_trans ?_ ((hd.symm.le.trans (measure_mono (subset_univ _))).trans (path_univ_le μ hm n))
    rw [← nsmul_eq_mul,← Finset.card_range (n+1),← Finset.sum_const,Finset.card_range]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [peak_sum μ hμ 0 hk',deep_zero,sq]
    exact mul_le_mul' (hmono hk') (hmono (Nat.sub_le _ _))
  · have hh := peak_disjoint n 0 hij
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp hh ⟨hx,hi'⟩ ⟨hy,hj'⟩

theorem spread_mul_le (hμ : μ.map (fun t => -t) = μ) (hm : μ univ ≤ 1) (n m : ℕ) (h : ℝ) :
    path μ m {x | h ≤ pos x m} * path μ n (below n h) ≤
      path μ n (below n 0) * ∑ k ∈ Finset.range (m+1), path μ k (below k 0) := by
  have hc : path μ m {x | h ≤ pos x m} ≤
      ∑ k ∈ Finset.range (m+1), path μ k (deep k h) * path μ (m-k) (below (m-k) 0) := by
    refine (measure_mono (peak_cover m h)).trans ((measure_biUnion_finset_le _ _).trans ?_)
    exact Finset.sum_le_sum fun k hk =>
      (peak_sum μ hμ h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
  refine (mul_le_mul_left hc _).trans ?_
  rw [Finset.sum_mul,← Finset.sum_range_reflect (fun k => path μ k (below k 0)),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [show m+1-1-k = m-k by omega,mul_right_comm]
  refine mul_le_mul_left ((deep_mul_le μ k n h).trans ?_) _
  rw [add_comm k n]
  exact below_add μ hm n k 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
