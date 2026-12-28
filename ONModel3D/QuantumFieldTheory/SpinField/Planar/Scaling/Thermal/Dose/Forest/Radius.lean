module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Layer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Root costs at the K-th neighbor distance, following
`crossover/cumulant.md` (6). Labels remain distinct even at coincident
positions. The comparison uses a fixed order of the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Real

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
  {x : I → LatticeBond} {r : I → ℝ} {order : I → ℕ} {K : ℕ} {R L t d : ℝ}

/-- All slots use their base site and the lattice cutoff is one step. -/
def gap (p q : LatticeBond) : ℝ := 1 + ‖p.1 - q.1‖

theorem gap_one (p q : LatticeBond) : 1 ≤ gap p q :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem gap_pos (p q : LatticeBond) : 0 < gap p q := zero_lt_one.trans_le (gap_one p q)

theorem gap_comm (p q : LatticeBond) : gap p q = gap q p := by
  rw [gap,gap,norm_sub_rev]

theorem gap_triangle (p q w : LatticeBond) : gap p q ≤ gap p w + gap q w := by
  rw [gap,gap,gap,norm_sub_rev q.1]
  linarith only [norm_sub_le_norm_sub_add_norm_sub p.1 w.1 q.1]

def height (L d : ℝ) : ℝ := max 0 (log (L/d))

theorem height_nonneg (L d : ℝ) : 0 ≤ height L d := le_max_left ..

theorem le_height (ht : 0 < t) (hL : 0 < L) (hd : 0 < d) :
    t ≤ height L d ↔ d ≤ L / exp t := by
  rw [height, le_max_iff, or_iff_right ht.not_ge, Real.le_log_iff_exp_le (div_pos hL hd),
    le_div_iff₀ hd, mul_comm, ← le_div_iff₀ (exp_pos t)]

/-- A radius smaller than the macroscopic cutoff must reach K *other*
labels. Larger radii never increase the root weight. -/
def Radius (R : ℝ) (K : ℕ) (x : I → LatticeBond) (r : I → ℝ) : Prop :=
  ∀ i, 0 < r i ∧ (r i < R →
    K ≤ (Finset.univ.filter fun j => i ≠ j ∧ gap (x i) (x j) ≤ r i).card)

/-- Logarithmic cost of the closest earlier label, with zero for the
first label in the order. -/
def seen (L : ℝ) (order : I → ℕ) (x : I → LatticeBond) (i : I) : ℝ :=
  (insert 0 ((Finset.univ.filter fun j => order j < order i).image
    fun j => height L (gap (x i) (x j)))).max' (Finset.insert_nonempty ..)

omit [DecidableEq I] in
theorem seen_nonneg (L : ℝ) (order : I → ℕ) (x : I → LatticeBond) (i : I) :
    0 ≤ seen L order x i :=
  Finset.le_max' _ _ (Finset.mem_insert_self ..)

omit [DecidableEq I] in
theorem seen_le_iff (ht : 0 < t) (hL : 0 < L) {i : I} :
    t ≤ seen L order x i ↔ ∃ j, order j < order i ∧ gap (x i) (x j) ≤ L / exp t := by
  constructor
  · intro h
    have hm := Finset.max'_mem (insert 0 ((Finset.univ.filter fun j =>
      order j < order i).image fun j => height L (gap (x i) (x j))))
      (Finset.insert_nonempty ..)
    rcases Finset.mem_insert.mp hm with he | he
    · exact (ht.not_ge (h.trans_eq he)).elim
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp he
    exact ⟨j,(Finset.mem_filter.mp hj).2,
      (le_height ht hL (gap_pos ..)).mp (h.trans_eq hj'.symm)⟩
  rintro ⟨j,hj,hj'⟩
  refine ((le_height ht hL (gap_pos ..)).mpr hj').trans ?_
  unfold seen
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩)

omit [DecidableEq I] in
theorem seen_congr {z : I → LatticeBond} {i : I}
    (h : ∀ j, order j ≤ order i → x j = z j) :
    seen L order x i = seen L order z i := by
  have he : (Finset.univ.filter fun j => order j < order i).image
      (fun j => height L (gap (x i) (x j))) =
      (Finset.univ.filter fun j => order j < order i).image
        (fun j => height L (gap (z i) (z j))) :=
    Finset.image_congr fun j hj => by
      rw [h i le_rfl,h j (Finset.mem_filter.mp hj).2.le]
  unfold seen
  simp only [he]

/-- Each root which has no early neighbor must have K later neighbors.
These groups are disjoint at each fixed level t. -/
theorem count_roots (hr : Radius R K x r) (ho : Function.Injective order)
    (hL : 0 < L) (hLR : L ≤ R) (s : Finset I) (ht : 0 < t) :
    K * (s.filter fun i => t ≤ height L (r i)).card ≤
      K * (s.filter fun i => t ≤ seen (2*L) order x i).card +
        (Finset.univ.filter fun i => t ≤ seen (2*L) order x i).card := by
  let A := s.filter fun i => t ≤ height L (r i)
  let B := s.filter fun i => t ≤ seen (2*L) order x i
  let D := A \ B
  let F (i : I) := Finset.univ.filter fun j => i ≠ j ∧ gap (x i) (x j) ≤ r i
  have hL' := mul_pos zero_lt_two hL
  have hs {i : I} (hi : i ∈ D) : r i ≤ L / exp t :=
    (le_height ht hL (hr i).1).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  have hK {i : I} (hi : i ∈ D) : K ≤ (F i).card :=
    (hr i).2 (((hs hi).trans_lt (div_lt_self hL (Real.one_lt_exp_iff.mpr ht))).trans_le hLR)
  have early {i j : I} (hi : i ∈ D) (hj : i ≠ j) (hij : gap (x i) (x j) ≤ 2*L / exp t) :
      order i < order j := by
    refine lt_of_not_ge fun h => (Finset.mem_sdiff.mp hi).2 ?_
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1,
      (seen_le_iff ht hL').mpr ⟨j,lt_of_le_of_ne h ((ho.ne hj).symm),hij⟩⟩
  have hd : (D : Set I).PairwiseDisjoint F := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun k hik hjk => ?_
    have he : gap (x i) (x j) ≤ 2*L / exp t := by
      have h1 := (Finset.mem_filter.mp hik).2.2.trans (hs hi)
      have h2 := (Finset.mem_filter.mp hjk).2.2.trans (hs hj)
      rw [mul_div_assoc,two_mul]
      exact (gap_triangle _ _ (x k)).trans (add_le_add h1 h2)
    exact (early hi hij he).not_ge (early hj hij.symm ((gap_comm ..).trans_le he)).le
  have hsub : D.biUnion F ⊆ Finset.univ.filter (fun i => t ≤ seen (2*L) order x i) := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hne,hg⟩ := (Finset.mem_filter.mp hij).2
    have he : gap (x i) (x j) ≤ 2*L / exp t := by
      rw [mul_div_assoc]
      exact (hg.trans (hs hi)).trans (le_mul_of_one_le_left (by positivity) one_le_two)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (seen_le_iff ht hL').mpr ⟨i,early hi hne he,(gap_comm ..).trans_le he⟩⟩
  have hc : K * D.card ≤ (D.biUnion F).card := by
    rw [Finset.card_biUnion hd,mul_comm,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hi => hK hi
  have hn : A.card ≤ B.card + D.card := by
    rw [add_comm,show D = A \ B from rfl,Finset.card_sdiff_add_card]
    exact Finset.card_le_card Finset.subset_union_left
  exact (Nat.mul_le_mul_left K hn).trans (by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (hc.trans (Finset.card_le_card hsub)) _)

theorem assign (hr : Radius R K x r) (ho : Function.Injective order)
    (hL : 0 < L) (hLR : L ≤ R) (s : Finset I) :
    (K : ℝ) * (∑ i ∈ s, height L (r i)) ≤
      K * (∑ i ∈ s, seen (2*L) order x i) + ∑ i, seen (2*L) order x i :=
  sum_of_count (fun _ => height_nonneg ..) (seen_nonneg _ _ _)
    (fun _ ht => count_roots hr ho hL hLR s ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
