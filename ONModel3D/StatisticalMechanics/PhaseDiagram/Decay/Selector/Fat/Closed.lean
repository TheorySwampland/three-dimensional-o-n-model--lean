module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Cell

/-! The permutations of the marks of two reflected labels which are not one cycle have small
weight in thin tubes, the first formula of lemma four of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (weight Tight Neutral gap dist share forest places charge Good good_of_neutral weight_sum
  mem_places)
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Different marks are in cells which do not touch. -/
def Apart (z : V → Cell) : Prop := ∀ a b, a ≠ b → 2 ≤ gap (z a) (z b)

omit [Fintype V] in
theorem Apart.injective {z : V → Cell} (h : Apart z) : Function.Injective z := fun a b hab => by
  by_contra hn
  have h1 := h a b hn
  rw [hab, Tube.gap_eq_zero.mpr rfl] at h1
  omega

/-- The places of the marks in the tubes around the root. -/
def spots (g : ℕ) (w : V → ℕ) (r : V) (x : Cell) : Finset (V → Cell) :=
  places (fun v => tube g (w v) x) (univ.erase r) fun _ => x

theorem mem_spots {g : ℕ} {w : V → ℕ} {r : V} {x : Cell} {z : V → Cell} :
    z ∈ spots g w r x ↔ z r = x ∧ ∀ v ≠ r, z v ∈ tube g (w v) x := by
  rw [spots, mem_places]
  constructor
  · intro h
    exact ⟨(h r).2 (by simp), fun v hv => (h v).1 (by simp [hv])⟩
  · rintro ⟨h1, h2⟩ v
    refine ⟨fun hv => h2 v (mem_erase.mp hv).1, fun hv => ?_⟩
    have : v = r := by simpa using hv
    rw [this, h1]

theorem spots_tube {g : ℕ} {w : V → ℕ} {r : V} {x : Cell} {z : V → Cell} (h : z ∈ spots g w r x)
    (v : V) : z v ∈ tube g (w v) x := by
  by_cases hv : v = r
  · rw [hv, (mem_spots.mp h).1]; exact self_mem_tube
  · exact (mem_spots.mp h).2 v hv

/-- The charges of the marks of one label. -/
def colour (g : ℕ) (z : V → Cell) : V → ZMod 3 := charge 1 (dist (side g) z)

/-- The bound of the sums over trees. -/
def trees (V : Type*) [Fintype V] : ℝ := forest V * 600 ^ (Fintype.card V - 1)

theorem trees_nonneg : 0 ≤ trees V := by rw [trees, forest]; positivity

theorem loss_nonneg {a b : ℕ} (h : a ≤ b) : 0 ≤ loss a b := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [loss]
  exact add_nonneg (by positivity) (div_nonneg (by linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)])
    (by positivity))

/-- The weight of the edges of one side. -/
def side_weight (g : ℕ) (nx : V → Option V) (z : V → Cell) : ℝ :=
  if Good (side g) nx z then weight (dist (side g) z) nx univ else 0

theorem side_weight_nonneg (g : ℕ) (nx : V → Option V) (z : V → Cell) : 0 ≤ side_weight g nx z := by
  rw [side_weight]
  split_ifs
  · refine prod_nonneg fun v _ => ?_
    rw [Tube.edge]
    rcases nx v with _ | j
    · exact zero_le_one
    · dsimp only
      split_ifs
      · exact inv_nonneg.mpr (mul_nonneg (side_pos g).le (Nat.cast_nonneg _))
      · exact zero_le_one
  · exact le_rfl

/-- The mass of the marks of one label except the root. -/
def shares (g : ℕ) (w : V → ℕ) (r : V) : ℝ :=
  ∏ v ∈ univ.erase r, share (side g) (2 ^ (g - 2 * w v)) (w v)

theorem shares_nonneg (g : ℕ) (w : V → ℕ) (r : V) : 0 ≤ shares g w r :=
  prod_nonneg fun v _ => by have := side_pos g; rw [share]; positivity

variable {w : V → ℕ} {w' : W → ℕ} {a b g : ℕ}

/-- The sum over the places of one side. -/
theorem side_sum (ha : 1 ≤ a) (hw : ∀ v, a ≤ w v ∧ w v ≤ b) (hab : a ≤ b) (hg : 2 * b ≤ g)
    {nx : V → Option V} (hne : ∀ i, nx i ≠ some i) (r : V) (x : Cell) :
    shares g w r * ∑ z ∈ spots g w r x, side_weight g nx z ≤ trees V ∧
      (¬ Tight nx univ → shares g w r * ∑ z ∈ spots g w r x, side_weight g nx z ≤
        trees V * loss a b) := by
  have h := weight_sum (setting ha hw hab hg x) hne r (fun _ => x) fun z hz u v => by
    have h1 (v : V) : z v ∈ tube g a x := tube_mono (hw v).1 (spots_tube hz v)
    refine (gap_tube (h1 u) (h1 v)).trans_eq ?_
    rw [← pow_add]
    congr 1
    omega
  have h2 : (((2 * b - a : ℕ) : ℝ)) = 2 * b - a := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h2] at h
  exact h

/-- One permutation which is not a cycle. -/
theorem closed_sum (ha : 1 ≤ a) (hw : ∀ v, a ≤ w v ∧ w v ≤ b) (hw' : ∀ v, a ≤ w' v ∧ w' v ≤ b)
    (hab : a ≤ b) (hg : 2 * b ≤ g) {σ : Equiv.Perm (V ⊕ W)} (hσ : ∀ u, σ u ≠ u)
    (hn : ¬ ∀ u v, σ.SameCycle u v) (r : V) (r' : W) (x x' : Cell) {K : ℝ} (hK : 1 ≤ K)
    (hcross : ∀ y ∈ tube g a x, ∀ y' ∈ tube g a x', (side g * gap y y')⁻¹ ≤ K) :
    shares g w r * shares g w' r' * ∑ z ∈ spots g w r x, ∑ z' ∈ spots g w' r' x',
      (if Apart z ∧ Apart z' ∧ Quiet σ (Sum.elim (colour g z) fun v => -colour g z' v) then
        ∏ u, (side g * gap (Sum.elim z z' u) (Sum.elim z z' (σ u)))⁻¹ else 0) ≤
      K ^ (Fintype.card V + Fintype.card W) * (trees V * trees W * loss a b) := by
  have hsub {z z'} (hz : z ∈ spots g w r x) (hz' : z' ∈ spots g w' r' x') :
      (if Apart z ∧ Apart z' ∧ Quiet σ (Sum.elim (colour g z) fun v => -colour g z' v) then
        ∏ u, (side g * gap (Sum.elim z z' u) (Sum.elim z z' (σ u)))⁻¹ else 0) ≤
      K ^ (Fintype.card V + Fintype.card W) *
        (side_weight g (left σ) z * side_weight g (right σ) z') := by
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      have hg1 : Good (side g) (left σ) z :=
        good_of_neutral le_rfl one_ne_zero h1.injective (left_quiet h3)
      have hg2 : Good (side g) (right σ) z' :=
        good_of_neutral le_rfl one_ne_zero h2.injective fun A hA => by
          have := right_quiet h3 A hA
          rw [sum_neg_distrib, neg_eq_zero] at this
          exact this
      have hd (y y' : Cell) : 0 ≤ side g * gap y y' := mul_nonneg (side_pos g).le (Nat.cast_nonneg _)
      rw [side_weight, side_weight, ite_eq_left hg1, ite_eq_left hg2]
      refine prod_le (d := fun u v => side g * gap (Sum.elim z z' u) (Sum.elim z z' v)) hK
        (fun _ _ => hd _ _) (fun v v' => ?_) fun v v' => ?_
      · exact hcross _ (tube_mono (hw v).1 (spots_tube hz v)) _
          (tube_mono (hw' v').1 (spots_tube hz' v'))
      · rw [Tube.gap_comm]
        exact hcross _ (tube_mono (hw v).1 (spots_tube hz v)) _
          (tube_mono (hw' v').1 (spots_tube hz' v'))
    · exact mul_nonneg (by positivity) (mul_nonneg (side_weight_nonneg _ _ _) (side_weight_nonneg _ _ _))
  have hl := side_sum ha hw hab hg (nx := left σ) (fun i h => hσ _ (left_eq.mp h)) r x
  have hr := side_sum ha hw' hab hg (nx := right σ) (fun i h => hσ _ (right_eq.mp h)) r' x'
  have h0 : 0 ≤ shares g w r * ∑ z ∈ spots g w r x, side_weight g (left σ) z :=
    mul_nonneg (shares_nonneg _ _ _) (sum_nonneg fun z _ => side_weight_nonneg _ _ _)
  have h0' : 0 ≤ shares g w' r' * ∑ z ∈ spots g w' r' x', side_weight g (right σ) z :=
    mul_nonneg (shares_nonneg _ _ _) (sum_nonneg fun z _ => side_weight_nonneg _ _ _)
  have hs := mul_nonneg (shares_nonneg g w r) (shares_nonneg g w' r')
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => sum_le_sum fun z' hz' => hsub hz hz') hs).trans ?_
  simp only [← mul_sum, ← sum_mul]
  calc _ = K ^ (Fintype.card V + Fintype.card W) *
        ((shares g w r * ∑ z ∈ spots g w r x, side_weight g (left σ) z) *
          (shares g w' r' * ∑ z ∈ spots g w' r' x', side_weight g (right σ) z)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases ht : Tight (left σ) univ
      · have ht' : ¬ Tight (right σ) univ := fun ht' => hn (same_of_tight ht ht')
        exact (mul_le_mul hl.1 (hr.2 ht') h0' trees_nonneg).trans_eq (by ring)
      · exact (mul_le_mul (hl.2 ht) hr.1 h0' (mul_nonneg trees_nonneg (loss_nonneg hab))).trans_eq
          (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
