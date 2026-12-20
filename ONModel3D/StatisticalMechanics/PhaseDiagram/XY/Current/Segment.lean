module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Orientations of the segments joining two marked vertices after removing
their pairings. A closed loop or a segment with both ends at the same mark
contributes no divergence. Its two choices can be included in the common
weight of the underlying unoriented configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open scoped Classical

variable {B : Type} [Fintype B]

/-- A true orientation goes from the first mark to the second. -/
def forward (a : B → Bool) : Finset B := Finset.univ.filter fun i => a i = true

def divergence (a : B → Bool) : ℤ := ∑ i, if a i then (1 : ℤ) else -1

theorem divergence_eq (a : B → Bool) :
    divergence a = 2 * ((forward a).card : ℤ) - Fintype.card B := by
  have he (i : B) : (if a i then (1 : ℤ) else -1) =
      2 * (if a i then (1 : ℤ) else 0) - 1 := by
    cases a i <;> decide
  unfold divergence forward
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,nsmul_one]

theorem divergence_flip (a : B → Bool) :
    divergence (fun i => !(a i)) = -divergence a := by
  unfold divergence
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if !(a i) then (1 : ℤ) else -1) = -(if a i then (1 : ℤ) else -1)
  cases a i <;> decide

def orientations (B : Type) [Fintype B] (q : ℤ) : Finset (B → Bool) :=
  Finset.univ.filter fun a => divergence a = q

theorem mem_orientations {q : ℤ} {a : B → Bool} :
    a ∈ orientations B q ↔ divergence a = q := by simp [orientations]

variable (B : Type) [Fintype B]

theorem card_neg (q : ℤ) : (orientations B (-q)).card = (orientations B q).card := by
  refine Finset.card_bij' (fun a _ i => !(a i)) (fun a _ i => !(a i)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_orientations,divergence_flip,mem_orientations.mp ha,neg_neg]
  · intro a ha
    rw [mem_orientations,divergence_flip,mem_orientations.mp ha]
  · intro a _
    funext i
    exact Bool.not_not _
  · intro a _
    funext i
    exact Bool.not_not _

/-- An orientation with divergence `2 * r` is determined by the subset of
segments going forward. Counting oversized subsets gives zero as well. -/
theorem card_double (r : ℕ) :
    (orientations B (2 * (r : ℤ))).card =
      if Fintype.card B % 2 = 0 then
        (Fintype.card B).choose (Fintype.card B / 2 + r) else 0 := by
  by_cases he : Fintype.card B % 2 = 0
  · let n := Fintype.card B / 2 + r
    let S := Finset.powersetCard n (Finset.univ : Finset B)
    have hS : S.card = (Fintype.card B).choose n := by simp [S]
    have h (a : B → Bool) : a ∈ orientations B (2 * (r : ℤ)) ↔ (forward a).card = n := by
      rw [mem_orientations,divergence_eq]
      unfold n
      omega
    let g (s : Finset B) (i : B) : Bool := decide (i ∈ s)
    have hg (s : Finset B) : forward (g s) = s := by
      ext i
      simp [forward,g]
    rw [ite_eq_left he]
    refine Eq.trans ?_ hS
    refine Finset.card_bij' (fun a _ => forward a) (fun s _ => g s) ?_ ?_ ?_ (fun s _ => hg s)
    · intro a ha
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(h a).mp ha⟩
    · intro s hs
      rw [h,hg]
      exact (Finset.mem_powersetCard.mp hs).2
    · intro a _
      funext i
      simp [g,forward]
  · rw [ite_eq_right he,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_orientations,divergence_eq] at ha
    omega

theorem card_zero :
    (orientations B 0).card =
      if Fintype.card B % 2 = 0 then (Fintype.card B).choose (Fintype.card B / 2) else 0 := by
  simpa using card_double B 0

theorem card_four :
    (orientations B 4).card =
      if Fintype.card B % 2 = 0 then
        (Fintype.card B).choose (Fintype.card B / 2 + 2) else 0 := by
  have h := card_double B 2
  rw [show 2 * ((2 : ℕ) : ℤ) = 4 by decide] at h
  exact h

theorem card_neg_four :
    (orientations B (-4)).card =
      if Fintype.card B % 2 = 0 then
        (Fintype.card B).choose (Fintype.card B / 2 + 2) else 0 := by
  rw [card_neg,card_four]

theorem zero_nonempty : (orientations B 0).Nonempty ↔ Fintype.card B % 2 = 0 := by
  rw [← Finset.card_pos,card_zero]
  split
  · exact iff_of_true (Nat.choose_pos (Nat.div_le_self _ _)) (by assumption)
  · omega

theorem four_nonempty :
    (orientations B 4).Nonempty ↔ Fintype.card B % 2 = 0 ∧ 4 ≤ Fintype.card B := by
  rw [← Finset.card_pos,card_four]
  split
  · rw [Nat.pos_iff_ne_zero,Nat.choose_ne_zero_iff]
    omega
  · omega

/-- The ratio is set to zero on odd sizes, where neither sector exists. -/
def ratio (L : ℕ) : ℝ :=
  if L % 2 = 0 then (L.choose (L / 2 + 2) : ℝ) / L.choose (L / 2) else 0

theorem ratio_nonneg (L : ℕ) : 0 ≤ ratio L := by
  unfold ratio
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem ratio_le_indicator (L : ℕ) : ratio L ≤ if 4 ≤ L then 1 else 0 := by
  unfold ratio
  split
  · split
    · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_middle _ _)) (Nat.cast_nonneg _)
    · rw [Nat.choose_eq_zero_of_lt (show L < L / 2 + 2 by omega),Nat.cast_zero,zero_div]
  · split
    · exact zero_le_one
    · exact le_rfl

theorem card_four_real :
    ((orientations B 4).card : ℝ) = (orientations B 0).card * ratio (Fintype.card B) := by
  rw [card_four,card_zero,ratio]
  split
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.div_le_self _ _)))).symm
  · simp

theorem sum_weight (q : ℤ) (w : ℝ) :
    (∑ _a ∈ orientations B q, w) = w * (orientations B q).card := by
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

variable {ι : Type*} (S : ι → Type) [∀ i, Fintype (S i)] (w : ι → ℝ)

/-- The weight of the charge-four sector is the source-free weight times
the binomial ratio, summed over the same unoriented configurations. -/
theorem weighted_four :
    (∑' i, w i * (orientations (S i) 4).card) =
      ∑' i, w i * (orientations (S i) 0).card * ratio (Fintype.card (S i)) := by
  apply tsum_congr
  intro i
  rw [card_four_real,mul_assoc]

/-- With weights normalized in the source-free sector this bounds the
charge-four mass by the probability of at least four connecting segments.
The indexing type need not be finite, allowing unbounded edge counts. -/
theorem weighted_four_le (hw : ∀ i, 0 ≤ w i)
    (hs : Summable fun i => w i * (orientations (S i) 0).card) :
    (∑' i, w i * (orientations (S i) 4).card) ≤
      ∑' i, if 4 ≤ Fintype.card (S i) then w i * (orientations (S i) 0).card else 0 := by
  let p := fun i => w i * (orientations (S i) 0).card
  let e := fun i => if 4 ≤ Fintype.card (S i) then p i else 0
  have hp (i) : 0 ≤ p i := mul_nonneg (hw i) (Nat.cast_nonneg _)
  have he : Summable e := by
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro i
      unfold e
      split
      · exact hp i
      · exact le_rfl
    · intro i
      unfold e
      split
      · exact le_rfl
      · exact hp i
  have hle (i) : p i * ratio (Fintype.card (S i)) ≤ e i := by
    have h := mul_le_mul_of_nonneg_left (ratio_le_indicator (Fintype.card (S i))) (hp i)
    simpa only [mul_ite,mul_one,mul_zero,e] using h
  rw [weighted_four]
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (ratio_nonneg _)) hle he) he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
