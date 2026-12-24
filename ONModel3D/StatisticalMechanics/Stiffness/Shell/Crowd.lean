module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi

/-! A power of the number of the sites in a finite set is bounded by the number of
the tuples of sites with mutual distances at least L, up to a power of the
volume of a box of radius L. This replaces the division into residue classes in
continuity/scalar-variance/shell.md (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {k : ℕ}

/-- The tuples of k sites of X with mutual distances at least L. -/
def tuples (L k : ℕ) (X : Finset Site) : Finset (Fin k → Site) :=
  open Classical in
    (Fintype.piFinset fun _ => X).filter fun f => ∀ i j, i ≠ j → (L:ℝ) ≤ dist (f i) (f j)

theorem mem_tuples {L : ℕ} {X : Finset Site} {f : Fin k → Site} :
    f ∈ tuples L k X ↔ (∀ i, f i ∈ X) ∧ ∀ i j, i ≠ j → (L:ℝ) ≤ dist (f i) (f j) := by
  classical
  rw [tuples, Finset.mem_filter, Fintype.mem_piFinset]

theorem tuples_card_le (L k : ℕ) (X : Finset Site) : (tuples L k X).card ≤ X.card ^ k := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sites of X far from all members of a tuple. -/
def apart (L : ℕ) (X : Finset Site) (f : Fin k → Site) : Finset Site :=
  X \ Finset.univ.biUnion fun i => move (f i) (box L)

theorem apart_card (L : ℕ) (X : Finset Site) (f : Fin k → Site) :
    X.card - k * (2 * L + 1) ^ 3 ≤ (apart L X f).card := by
  have h : (Finset.univ.biUnion fun i => move (f i) (box L)).card ≤ k * (2 * L + 1) ^ 3 := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin])
    rw [move, Finset.card_map, Pressure.box_card]
  have h1 := Finset.le_card_sdiff (Finset.univ.biUnion fun i => move (f i) (box L)) X
  rw [apart]
  omega

theorem cons_mem {L : ℕ} {X : Finset Site} {f : Fin k → Site} (hf : f ∈ tuples L k X) {y : Site}
    (hy : y ∈ apart L X f) : (Fin.cons y f : Fin (k + 1) → Site) ∈ tuples L (k + 1) X := by
  obtain ⟨h1, h2⟩ := mem_tuples.mp hf
  obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hy
  have h5 (i : Fin k) : (L:ℝ) ≤ dist (f i) y := Walk.dist_of_notMem fun h =>
    h4 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
  refine mem_tuples.mpr ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h3
    · simpa using h1 i
  · refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j)
      (fun i => Fin.cases (fun _ => ?_) (fun j h => ?_) j) i
    · simpa [dist_comm y] using h5 j
    · simpa using h5 i
    · simpa using h2 i j fun hij => h (congrArg _ hij)

/-- Tuples are chosen one site after the other. -/
theorem tuples_card (L : ℕ) (X : Finset Site) (k : ℕ) :
    (X.card - k * (2 * L + 1) ^ 3) ^ k ≤ (tuples L k X).card := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact ⟨Fin.elim0, mem_tuples.mpr ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    let M := (2 * L + 1) ^ 3
    have h0 : X.card - (k + 1) * M ≤ X.card - k * M :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
    calc (X.card - (k + 1) * M) ^ (k + 1) ≤ (X.card - k * M) ^ k * (X.card - k * M) := by
          rw [pow_succ]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h0 k) h0
      _ ≤ (tuples L k X).card * (X.card - k * M) := Nat.mul_le_mul_right _ ih
      _ ≤ ∑ f ∈ tuples L k X, (apart L X f).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ fun f _ => apart_card L X f
      _ = ((tuples L k X).sigma fun f => apart L X f).card := (Finset.card_sigma _ _).symm
      _ ≤ (tuples L (k + 1) X).card := by
          refine Finset.card_le_card_of_injOn (fun p => Fin.cons p.2 p.1) (fun p hp => ?_)
            fun p _ q _ h => ?_
          · obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
            exact cons_mem h1 h2
          · obtain ⟨h1, h2⟩ := Fin.cons_injective2 h
            exact Sigma.ext h2 (heq_of_eq h1)

/-- The power of the number of sites. -/
theorem card_pow_le (L : ℕ) (X : Finset Site) (k : ℕ) :
    X.card ^ k ≤ (2 * k * (2 * L + 1) ^ 3) ^ k + 2 ^ k * (tuples L k X).card := by
  have h := tuples_card L X k
  rcases le_total X.card (2 * (k * (2 * L + 1) ^ 3)) with h1 | h1
  · rw [mul_assoc]
    exact (Nat.pow_le_pow_left h1 k).trans (Nat.le_add_right _ _)
  · calc X.card ^ k ≤ (2 * (X.card - k * (2 * L + 1) ^ 3)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * (X.card - k * (2 * L + 1) ^ 3) ^ k := mul_pow _ _ _
      _ ≤ _ := (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
