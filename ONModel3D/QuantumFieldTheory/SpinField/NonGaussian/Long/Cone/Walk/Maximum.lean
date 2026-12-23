module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Line
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Tactic.Linarith

/-! Decompose a walk at its first maximum. After reversal the part before it stays below its starting point, and the part after it does so up to a null event. The exchange of the two parts uses only the symmetry of one increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set
open scoped ENNReal

variable {n a b : ℕ} {h : ℝ}

/-- The walk stays below the level `h` after its start. -/
def below (n : ℕ) (h : ℝ) : Set (Fin n → ℝ) := {x | ∀ j, 0 < j → j ≤ n → pos x j < h}

def flat (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, 0 < j → j ≤ n → pos x j ≤ 0}

/-- The walk stays strictly below its start and finishes at depth `h`. -/
def deep (n : ℕ) (h : ℝ) : Set (Fin n → ℝ) := below n 0 ∩ {x | pos x n ≤ -h}

/-- The first maximum is attained after `k` increments, at height at least `h`. -/
def peak (n k : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j < k, pos x j < pos x k) ∧ (∀ j, k < j → j ≤ n → pos x j ≤ pos x k) ∧ h ≤ pos x k}

theorem measurable_below (n : ℕ) (h : ℝ) : MeasurableSet (below n h) := by
  simp only [below,ofPred_forall]
  exact .iInter fun j => .iInter fun _ => .iInter fun _ =>
    measurableSet_lt (measurable_pos j) measurable_const

theorem measurable_flat (n : ℕ) : MeasurableSet (flat n) := by
  simp only [flat,ofPred_forall]
  exact .iInter fun j => .iInter fun _ => .iInter fun _ =>
    measurableSet_le (measurable_pos j) measurable_const

theorem measurable_deep (n : ℕ) (h : ℝ) : MeasurableSet (deep n h) :=
  (measurable_below n 0).inter (measurableSet_le (measurable_pos n) measurable_const)

theorem measurable_peak (n k : ℕ) (h : ℝ) : MeasurableSet (peak n k h) := by
  simp only [peak,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pos j) (measurable_pos k)).inter
    ((MeasurableSet.iInter fun j => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (measurable_pos j) (measurable_pos k)).inter
      (measurableSet_le measurable_const (measurable_pos k)))

theorem deep_zero (n : ℕ) : deep n 0 = below n 0 := by
  refine inter_eq_left.mpr fun x hx => ?_
  change pos x n ≤ -0
  rw [neg_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact (hx n hn le_rfl).le

variable (μ : Measure ℝ) [SigmaFinite μ]

theorem peak_measure (hμ : μ.map (fun t => -t) = μ) (a b : ℕ) (h : ℝ) :
    path μ (a+b) (peak (a+b) a h) = path μ a (deep a h) * path μ b (flat b) := by
  rw [← (reverse_preserving μ hμ).measure_preimage (measurable_deep a h).nullMeasurableSet]
  refine path_append μ (measurable_peak _ _ _) fun x y => ?_
  simp only [peak,mem_ofPred_eq,mem_preimage,deep,below,flat,mem_inter_iff]
  have hx := pos_append_left x y (le_refl a)
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨⟨fun j hj hj' => ?_,?_⟩,fun j hj hj' => ?_⟩
    · rw [pos_reverse x hj',sub_neg,← hx,← pos_append_left x y (Nat.sub_le a j)]
      exact h₁ _ (by omega)
    · rw [pos_reverse x le_rfl,Nat.sub_self,pos_zero,zero_sub,neg_le_neg_iff,← hx]
      exact h₃
    · have := h₂ (a+j) (by omega) (by omega)
      rw [hx,pos_append_right] at this
      linarith only [this]
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    rw [hx]
    refine ⟨fun j hj => ?_,fun j hj hj' => ?_,?_⟩
    · have := h₁ (a-j) (by omega) (Nat.sub_le _ _)
      rw [pos_reverse x (Nat.sub_le _ _),Nat.sub_sub_self hj.le,sub_neg] at this
      rwa [pos_append_left x y hj.le]
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj.le
      rw [pos_append_right]
      linarith only [h₃ i (by omega) (by omega)]
    · rwa [pos_reverse x le_rfl,Nat.sub_self,pos_zero,zero_sub,neg_le_neg_iff] at h₂

theorem peak_disjoint (n : ℕ) (h : ℝ) :
    Pairwise (fun i j : ℕ => Disjoint (peak n i h ∩ {_x | i ≤ n}) (peak n j h ∩ {_x | j ≤ n})) := by
  have hh : ∀ i j : ℕ, i < j → Disjoint (peak n i h ∩ {_x | i ≤ n}) (peak n j h ∩ {_x | j ≤ n}) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge (hx.1.2.1 j hij hy.2) (hy.1.1 i hij)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hh i j h
  · exact (hh j i h).symm

theorem peak_cover (n : ℕ) (h : ℝ) :
    {x : Fin n → ℝ | h ≤ pos x n} ⊆ ⋃ k ∈ Finset.range (n+1), peak n k h := by
  intro x hx
  classical
  let P := fun k => k ≤ n ∧ ∀ j ≤ n, pos x j ≤ pos x k
  have he : ∃ k, P k := by
    obtain ⟨k,hk,hm⟩ := Finset.exists_max_image (Finset.range (n+1)) (pos x) ⟨0,by simp⟩
    exact ⟨k,by simpa [Nat.lt_succ_iff] using hk,fun j hj => hm j (by simpa [Nat.lt_succ_iff] using hj)⟩
  obtain ⟨hk,hm⟩ := Nat.find_spec he
  refine mem_biUnion (x := Nat.find he) (by simpa [Nat.lt_succ_iff] using hk) ⟨fun j hj => ?_,
    fun j _ hj => hm j hj,(show h ≤ pos x n from hx).trans (hm n le_rfl)⟩
  by_contra! hl
  exact Nat.find_min he hj ⟨hj.le.trans hk,fun i hi => (hm i hi).trans hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
