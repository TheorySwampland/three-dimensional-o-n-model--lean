module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.GraphBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! A discrete intermediate value estimate for the split pair. A
reading that changes little in one lattice step, and has many nearby
values at every site, cannot traverse many disjoint ranges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics PhaseDiagram

variable {r : ℕ} {c u v : Site} {f : Site → ℝ} {d t : ℝ}

private theorem crossing
    (h : ∀ w ∈ move c (box r), ∀ i : Fin 3, w + Pi.single i 1 ∈ move c (box r) →
      |f w - f (w + Pi.single i 1)| ≤ d)
    (hu : u ∈ move c (box r)) (hv : v ∈ move c (box r)) (ha : f u < t) (hb : t ≤ f v) :
    ∃ w ∈ move c (box r), t ≤ f w ∧ f w ≤ t+d := by
  by_contra! hn
  let G : SimpleGraph Site := {
    Adj := fun x y => x ≠ y ∧ (f x < t ↔ f y < t)
    symm := ⟨fun _ _ he => ⟨he.1.symm, he.2.symm⟩⟩
    loopless := ⟨fun _ he => he.1 rfl⟩ }
  have hg (x) (hx : x ∈ move c (box r)) (i : Fin 3)
      (hy : x + Pi.single i 1 ∈ move c (box r)) : G.Adj x (x + Pi.single i 1) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h _ hx i hy)
    refine ⟨fun he => ?_, fun hl => lt_of_not_ge fun hh => ?_,
      fun hl => lt_of_not_ge fun hh => ?_⟩
    · simpa using congrFun he i
    · linarith only [h₁,hl,hn _ hy hh]
    · linarith only [h₂,hl,hn _ hx hh]
  have reach {x y} (p : G.Walk x y) : f x < t ↔ f y < t := by
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact h.2.trans ih
  obtain ⟨p⟩ := Scalar.move_box_connected G r c hg _ hu _ hv
  exact hb.not_gt ((reach p).mp ha)

/-- Use one disjoint set of intermediate sites for each interval
of width four times the one-step error. The diameter bound depends
only on the volume fraction, independent of the radius. -/
theorem packing {S : Finset Site} {N : ℕ} {D : ℝ} (hd : 0 < d)
    (hN : (S.card : ℝ) < N * D)
    (h : ∀ w ∈ move c (box r), ∀ i : Fin 3, w + Pi.single i 1 ∈ move c (box r) →
      |f w - f (w + Pi.single i 1)| ≤ d)
    (hs : ∀ w ∈ move c (box r), ∃ E ⊆ S, D ≤ (E.card : ℝ) ∧ ∀ z ∈ E, |f z - f w| ≤ d)
    (hu : u ∈ move c (box r)) (hv : v ∈ move c (box r)) :
    f v ≤ f u + 4 * N * d := by
  by_contra! hn
  let a (i : ℕ) := f u + 4 * ((i:ℝ)+1) * d
  have hp (i) (hi : i ∈ Finset.range N) :
      ∃ E ⊆ S, D ≤ (E.card : ℝ) ∧ ∀ z ∈ E, a i - d ≤ f z ∧ f z ≤ a i + 2*d := by
    have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast (Finset.mem_range.mp hi)
    have h₁ : f u < a i := lt_add_of_pos_right _ (by positivity)
    have h₂ : a i ≤ f v :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi' (by norm_num)) hd.le)).trans hn.le
    obtain ⟨w,hw,hl,hr⟩ := crossing h hu hv h₁ h₂
    obtain ⟨E,hE,hc,he⟩ := hs w hw
    refine ⟨E,hE,hc,fun z hz => ?_⟩
    obtain ⟨ha,hb⟩ := abs_le.mp (he z hz)
    constructor <;> linarith only [ha,hb,hl,hr]
  choose! E hE hvol hval using hp
  have hdis (i j) (hi : i ∈ Finset.range N) (hj : j ∈ Finset.range N) (hij : i < j) :
      Disjoint (E i) (E j) := by
    have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hgap : a i + 2*d < a j - d := by
      unfold a
      linarith only [hd, mul_le_mul_of_nonneg_right hcast hd.le]
    exact Finset.disjoint_left.mpr fun z hz hz' =>
      hgap.not_ge ((hval j hj z hz').1.trans (hval i hi z hz).2)
  have hpw : (Finset.range N : Set ℕ).PairwiseDisjoint E := by
    intro i hi j hj hne
    rcases hne.lt_or_gt with hij | hij
    · exact hdis i j hi hj hij
    · exact (hdis j i hj hi hij).symm
  apply hN.not_ge
  have hsub : (Finset.range N).biUnion E ⊆ S := Finset.biUnion_subset.mpr hE
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub))
  rw [Finset.card_biUnion hpw, Nat.cast_sum]
  simpa only [Finset.card_range, nsmul_eq_mul] using
    Finset.card_nsmul_le_sum (Finset.range N) (fun i => (E i).card : ℕ → ℝ) D hvol

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
