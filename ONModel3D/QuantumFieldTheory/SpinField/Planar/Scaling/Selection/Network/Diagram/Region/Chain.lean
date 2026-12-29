module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contract each concentric chain into its full closed protection shell.
The gaps of two such shells cannot cross: a crossing reaches the boundary
of an open gap, which belongs to one of its two neighboring marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram

open Set QFTInfra.Foundation

abbrev Branch (s : Shape) := Leg s ⊕ Chain s

variable {s : Shape} {A B : ℝ}

def first : Branch s → Node s
  | .inl i => .inl i
  | .inr i => .inr ⟨i,0⟩

def last : Branch s → Node s
  | .inl i => .inl i
  | .inr i => .inr ⟨i,Fin.last (s.2.2 i)⟩

def branch : Node s → Branch s
  | .inl i => .inl i
  | .inr w => .inr w.1

def innerRadius (A B : ℝ) (x : Data s) (i : Branch s) : ℝ := lower A B x (first i)

def outer (A B : ℝ) (x : Data s) (i : Branch s) : ℝ := upper A B x (last i)

def cover (A B : ℝ) (x : Data s) (i : Branch s) : Set (Point 2) :=
  {y | innerRadius A B x i ≤ radius (y-center x (first i)) ∧
    radius (y-center x (first i)) ≤ outer A B x i}

@[simp] theorem branch_first (i : Branch s) : branch (first i) = i := by
  cases i <;> rfl

@[simp] theorem branch_last (i : Branch s) : branch (last i) = i := by
  cases i <;> rfl

theorem center_last (x : Data s) (i : Branch s) : center x (last i) = center x (first i) := by
  cases i <;> rfl

private theorem one_le_base (hA : 1 < A) (hB : A^2 < B) : 1 ≤ B := by
  have ha : 1 < A * A := by nlinarith
  exact ((show 1 < A^2 by simpa only [pow_two] using ha).trans hB).le

private theorem mark_size_mono (hB : 1 ≤ B) (x : Data s) (i : Chain s)
    {k l : Fin (s.2.2 i+1)} (hkl : k.val ≤ l.val) :
    size B x (.inr ⟨i,k⟩) ≤ size B x (.inr ⟨i,l⟩) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hkl) (x.2 i).2.property.le

theorem region_subset_cover (hA : 1 < A) (hB : A^2 < B) (x : Data s) (k : Node s) :
    region A B x k ⊆ cover A B x (branch k) := by
  rcases k with k | ⟨i,k⟩
  · exact Subset.rfl
  · intro y hy
    have h₁ := mark_size_mono (one_le_base hA hB) x i (k := 0) (l := k) (Nat.zero_le _)
    have h₂ := mark_size_mono (one_le_base hA hB) x i (k := k) (l := Fin.last _) (Nat.le_of_lt_succ k.isLt)
    have ha : 0 ≤ A := by linarith
    exact ⟨(div_le_div_of_nonneg_right h₁ ha).trans hy.1, hy.2.trans (mul_le_mul_of_nonneg_left h₂ ha)⟩

theorem cover_radii (hA : 1 < A) (hB : A^2 < B) (x : Data s) (i : Branch s) :
    0 ≤ innerRadius A B x i ∧ innerRadius A B x i < outer A B x i := by
  have hb := zero_lt_one.trans_le (one_le_base hA hB)
  refine ⟨lower_nonneg hA hb x (first i), (lower_lt_upper hA hb x (first i)).trans_le ?_⟩
  rcases i with i | i
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left
      (mark_size_mono (one_le_base hA hB) x i (k := 0) (l := Fin.last _) (Nat.zero_le _))
      (by linarith)

theorem gap_subset_cover (hA : 1 < A) (hB : A^2 < B) (x : Data s)
    (i : Chain s) (j : Fin (s.2.2 i)) :
    gap A B x i j ⊆ cover A B x (.inr i) := by
  intro y hy
  have hb := zero_lt_one.trans_le (one_le_base hA hB)
  have ha : 0 ≤ A := by linarith
  have hm := mark_size_mono (one_le_base hA hB) x i (k := 0) (l := j.castSucc) (Nat.zero_le _)
  have hn := mark_size_mono (one_le_base hA hB) x i (k := j.succ) (l := Fin.last _)
    (Nat.le_of_lt_succ j.succ.isLt)
  exact ⟨((div_le_div_of_nonneg_right hm ha).trans_lt
    (lower_lt_upper hA hb x (.inr ⟨i,j.castSucc⟩))).le.trans hy.1.le,
    (hy.2.trans (lower_lt_upper hA hb x (.inr ⟨i,j.succ⟩))).le.trans
      (mul_le_mul_of_nonneg_left hn ha)⟩

theorem successive_gap (hA : 1 < A) (hB : A^2 < B) (x : Data s)
    (i : Chain s) (j : Fin (s.2.2 i)) :
    upper A B x (.inr ⟨i,j.castSucc⟩) < lower A B x (.inr ⟨i,j.succ⟩) := by
  have hb := zero_lt_one.trans_le (one_le_base hA hB)
  let R := (x.2 i).2.val
  change A * (R * B^j.val) < R * B^(j.val+1) / A
  apply (lt_div_iff₀ (zero_lt_one.trans hA)).mpr
  rw [pow_succ]
  calc
    A * (R * B^j.val) * A = A^2 * (R * B^j.val) := by ring
    _ < B * (R * B^j.val) := mul_lt_mul_of_pos_right hB
      (mul_pos (x.2 i).2.property (pow_pos hb _))
    _ = R * (B^j.val * B) := by ring

/-- Each point of the full shell belongs to a mark or to an intervening
open gap. The endpoints of a gap belong to the neighboring marks. -/
theorem cover_cases (x : Data s) {i : Branch s} {y : Point 2} (hy : y ∈ cover A B x i) :
    (∃ k : Node s, branch k = i ∧ y ∈ region A B x k) ∨
    (∃ j : Chain s, ∃ k : Fin (s.2.2 j), i = .inr j ∧ y ∈ gap A B x j k) := by
  classical
  rcases i with i | i
  · exact Or.inl ⟨.inl i, rfl, hy⟩
  · let d := radius (y - (x.2 i).1)
    let R := (x.2 i).2.val
    let L (k : ℕ) := R * B^k / A
    let U (k : ℕ) := A * (R * B^k)
    have hlo : L 0 ≤ d := hy.1
    have hhi : d ≤ U (s.2.2 i) := hy.2
    have he : ∃ n, d ≤ U n := ⟨_, hhi⟩
    let n := Nat.find he
    have hn : n ≤ s.2.2 i := Nat.find_min' he hhi
    have hnd : d ≤ U n := Nat.find_spec he
    by_cases h : L n ≤ d
    · exact Or.inl ⟨.inr ⟨i,⟨n,Nat.lt_succ_of_le hn⟩⟩, rfl, h, hnd⟩
    · have hp : 0 < n := by
        by_contra! hz
        exact h (by simpa only [Nat.eq_zero_of_le_zero hz] using hlo)
      let j : Fin (s.2.2 i) := ⟨n-1, by omega⟩
      have hj : j.val+1 = n := by change (n-1)+1 = n; omega
      refine Or.inr ⟨i,j,rfl,?_⟩
      change U j.val < d ∧ d < L (j.val+1)
      rw [hj]
      exact ⟨lt_of_not_ge (Nat.find_min he (by change n-1 < n; omega)), lt_of_not_ge h⟩

theorem cover_eq (hA : 1 < A) (hB : A^2 < B) (x : Data s) (i : Branch s) :
    cover A B x i =
      {y | (∃ k : Node s, branch k = i ∧ y ∈ region A B x k) ∨
        (∃ j : Chain s, ∃ k : Fin (s.2.2 j), i = .inr j ∧ y ∈ gap A B x j k)} := by
  ext y
  refine ⟨cover_cases x, ?_⟩
  rintro (⟨k,rfl,hk⟩ | ⟨j,k,rfl,hk⟩)
  · exact region_subset_cover hA hB x k hk
  · exact gap_subset_cover hA hB x j k hk

theorem Valid.disjoint_cover_region {x : Data s} (h : Valid A B x) {i : Branch s}
    {k : Node s} (hi : i ≠ branch k) : Disjoint (cover A B x i) (region A B x k) := by
  refine Set.disjoint_left.mpr fun y hy hk => ?_
  rcases cover_cases x hy with ⟨l,hl,hy⟩ | ⟨j,l,_,hy⟩
  · have hne : l ≠ k := fun he => hi (hl.symm.trans (congrArg branch he))
    exact (disjoint_left.mp (h.disjoint hne)) hy hk
  · exact (disjoint_left.mp (h.empty j l k)) hy hk

private theorem region_nonempty (hA : 1 < A) (hB : 0 < B) (x : Data s) (i : Node s) :
    (region A B x i).Nonempty := by
  have hl := lower_nonneg hA hB x i
  have hu := (lower_lt_upper hA hB x i).le
  have hp (c : Point 2) : radius (c-c) = 0 := by simp [radius]
  have hmem : upper A B x i ∈ Icc
      (shellNear (radius (center x i-center x i)) (lower A B x i) (upper A B x i))
      (radius (center x i-center x i) + upper A B x i) := by
    rw [hp]
    simp only [shellNear, zero_sub, sub_zero, zero_add]
    exact ⟨max_le (hl.trans hu) (max_le (by linarith) hu), le_rfl⟩
  obtain ⟨y, hy, hy', _⟩ := (radius_shell_distance_iff (center x i) (center x i)
    hl hu (upper A B x i)).mpr hmem
  exact ⟨y, hy, hy'⟩

theorem Valid.disjoint_cover {x : Data s} (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {i j : Branch s} (hij : i ≠ j) : Disjoint (cover A B x i) (cover A B x j) := by
  refine disjoint_left.mpr fun y hiy hjy => ?_
  rcases cover_cases x hiy with ⟨k,hk,hregion⟩ | ⟨c,k,rfl,hgap⟩
  · exact disjoint_left.mp (h.disjoint_cover_region (hk.symm ▸ Ne.symm hij)) hjy hregion
  let a := upper A B x (.inr ⟨c,k.castSucc⟩)
  let b := lower A B x (.inr ⟨c,k.succ⟩)
  let z := (x.2 c).1
  let p := center x (first j)
  let L := shellNear (radius (p-z)) (innerRadius A B x j) (outer A B x j)
  let U := radius (p-z) + outer A B x j
  change a < radius (y-z) ∧ radius (y-z) < b at hgap
  have hrad := cover_radii hA hB x j
  have hI (t : ℝ) : (∃ v ∈ cover A B x j, radius (v-z) = t) ↔ t ∈ Icc L U := by
    simpa only [cover, mem_ofPred_eq, and_assoc] using
      radius_shell_distance_iff p z hrad.1 hrad.2.le t
  have hy := (hI _).mp ⟨y,hjy,rfl⟩
  have hb := zero_lt_one.trans_le (one_le_base hA hB)
  obtain ⟨v,hv⟩ := region_nonempty hA hb x (first j)
  have hvj : v ∈ cover A B x j := by
    simpa only [branch_first] using region_subset_cover hA hB x (first j) hv
  have hvI := (hI _).mp ⟨v,hvj,rfl⟩
  have hvg : ¬ (a < radius (v-z) ∧ radius (v-z) < b) :=
    fun hh => disjoint_left.mp (h.empty c k (first j)) hh hv
  by_cases ha : radius (v-z) ≤ a
  · obtain ⟨q,hq,hqa⟩ := (hI a).mpr ⟨hvI.1.trans ha, hgap.1.le.trans hy.2⟩
    have hqr : q ∈ region A B x (.inr ⟨c,k.castSucc⟩) := by
      change lower A B x (.inr ⟨c,k.castSucc⟩) ≤ radius (q-z) ∧ radius (q-z) ≤ a
      rw [hqa]
      exact ⟨(lower_lt_upper hA hb x _).le, le_rfl⟩
    exact disjoint_left.mp (h.disjoint_cover_region (i := j) (k := .inr ⟨c,k.castSucc⟩) hij.symm) hq hqr
  · have hbb : b ≤ radius (v-z) := le_of_not_gt fun ht => hvg ⟨lt_of_not_ge ha,ht⟩
    obtain ⟨q,hq,hqb⟩ := (hI b).mpr ⟨hy.1.trans hgap.2.le, hbb.trans hvI.2⟩
    have hqr : q ∈ region A B x (.inr ⟨c,k.succ⟩) := by
      change b ≤ radius (q-z) ∧ radius (q-z) ≤ upper A B x (.inr ⟨c,k.succ⟩)
      rw [hqb]
      exact ⟨le_rfl, (lower_lt_upper hA hb x _).le⟩
    exact disjoint_left.mp (h.disjoint_cover_region (i := j) (k := .inr ⟨c,k.succ⟩) hij.symm) hq hqr

/-- An entire child branch fits in the innermost hole of a parent branch. -/
def BranchInside (A B : ℝ) (x : Data s) (i j : Branch s) : Prop :=
  radius (center x (first i)-center x (first j)) + outer A B x i < innerRadius A B x j

theorem BranchInside.trans (hA : 1 < A) (hB : A^2 < B) {x : Data s} {i j k : Branch s}
    (hij : BranchInside A B x i j) (hjk : BranchInside A B x j k) : BranchInside A B x i k := by
  unfold BranchInside at *
  linarith [radius_triangle (center x (first i)) (center x (first j)) (center x (first k)),
    (cover_radii hA hB x j).2]

theorem disjoint_cover_iff (hA : 1 < A) (hB : A^2 < B) (x : Data s) (i j : Branch s) :
    Disjoint (cover A B x i) (cover A B x j) ↔
      outer A B x i + outer A B x j < radius (center x (first i)-center x (first j)) ∨
      BranchInside A B x j i ∨ BranchInside A B x i j := by
  let p := center x (first i)
  let q := center x (first j)
  let d := radius (p-q)
  have hcomm : radius (q-p) = d := radius_distance_comm _ _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hi := cover_radii hA hB x i
  have hj := cover_radii hA hB x j
  change Disjoint (cover A B x i) (cover A B x j) ↔
    outer A B x i + outer A B x j < d ∨ radius (q-p) + outer A B x j < innerRadius A B x i ∨
      d + outer A B x i < innerRadius A B x j
  rw [hcomm]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨h₀,h₁,h₂⟩ := hn
    let L := shellNear d (innerRadius A B x j) (outer A B x j)
    let t := max (innerRadius A B x i) L
    have hi' := hi.2.le
    have hj' := hj.2.le
    have h₃ : t ≤ outer A B x i := max_le hi'
      (max_le (hi.1.trans hi') (max_le (by linarith) (by linarith)))
    have h₄ : t ≤ d + outer A B x j := max_le h₁
      (max_le (by linarith [hj.1]) (max_le (by linarith [hj.1]) (by linarith)))
    obtain ⟨y,hy₁,hy₂,hy₃⟩ := (radius_shell_distance_iff q p hj.1 hj' t).mpr
      (by rw [hcomm]; exact ⟨le_max_right _ _, h₄⟩)
    have hy : y ∈ cover A B x i := by
      change innerRadius A B x i ≤ radius (y-p) ∧ radius (y-p) ≤ outer A B x i
      rw [hy₃]
      exact ⟨le_max_left _ _, h₃⟩
    exact disjoint_left.mp h hy (show y ∈ cover A B x j from ⟨hy₁,hy₂⟩)
  · rintro (h | h | h)
    all_goals
      refine disjoint_left.mpr fun y hy hz => ?_
      change innerRadius A B x i ≤ radius (y-p) ∧ radius (y-p) ≤ outer A B x i at hy
      change innerRadius A B x j ≤ radius (y-q) ∧ radius (y-q) ≤ outer A B x j at hz
      obtain ⟨hy₁,hy₂⟩ := hy
      obtain ⟨hz₁,hz₂⟩ := hz
    · have ht := radius_triangle p y q
      rw [radius_distance_comm p y] at ht
      linarith
    · have ht := radius_triangle y q p
      rw [hcomm] at ht
      linarith
    · linarith [radius_triangle y p q]

theorem Valid.separated_cover {x : Data s} (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {i j : Branch s} (hij : i ≠ j) :
    outer A B x i + outer A B x j < radius (center x (first i)-center x (first j)) ∨
      BranchInside A B x j i ∨ BranchInside A B x i j :=
  (disjoint_cover_iff hA hB x i j).mp (h.disjoint_cover hA hB hij)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram
end
