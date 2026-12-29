module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Closed protection regions are separated by a positive exterior
margin or by strict containment in a hole. The same distance interval
tests whether a chain's open gap contains any part of another region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram

open MeasureTheory Set QFTInfra.Foundation

variable {s : Shape} {A B : ℝ}

theorem lower_nonneg (hA : 1 < A) (hB : 0 < B) (x : Data s) (i : Node s) :
    0 ≤ lower A B x i := by
  cases i with
  | inl i => exact le_rfl
  | inr w => exact div_nonneg (positive hB x (.inr w)).le (by linarith)

theorem lower_lt_upper (hA : 1 < A) (hB : 0 < B) (x : Data s) (i : Node s) :
    lower A B x i < upper A B x i := by
  have hp := positive hB x i
  have hu : size B x i < upper A B x i := by
    simpa only [upper, one_mul] using mul_lt_mul_of_pos_right hA hp
  cases i with
  | inl i => exact hp.trans hu
  | inr w => exact (div_lt_self hp hA).trans hu

/-- An inner node's entire closed outer ball lies strictly in the outer
node's hole. Arguments are ordered from the inner node to the outer one. -/
def Inside (A B : ℝ) (x : Data s) (i j : Node s) : Prop :=
  radius (center x i - center x j) + upper A B x i < lower A B x j

theorem disjoint_region_iff (hA : 1 < A) (hB : 0 < B) (x : Data s) (i j : Node s) :
    Disjoint (region A B x i) (region A B x j) ↔
      upper A B x i + upper A B x j < radius (center x i-center x j) ∨
      radius (center x i-center x j) + upper A B x j < lower A B x i ∨
      radius (center x i-center x j) + upper A B x i < lower A B x j := by
  let d := radius (center x i - center x j)
  have hcomm : radius (center x j - center x i) = d :=
    radius_distance_comm _ _
  have hi := lower_lt_upper hA hB x i
  have hj := lower_lt_upper hA hB x j
  have hi₀ := lower_nonneg hA hB x i
  have hj₀ := lower_nonneg hA hB x j
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨hij, hji, hij'⟩ := hn
    let t := max (lower A B x i) (shellNear d (lower A B x j) (upper A B x j))
    have ht₁ : t ≤ upper A B x i := max_le hi.le
      (max_le (hi₀.trans hi.le) (max_le (by linarith) (by linarith)))
    have ht₂ : t ≤ d + upper A B x j := max_le hji
      (max_le (by linarith) (max_le (by linarith) (by linarith)))
    obtain ⟨y, hy₁, hy₂, hy₃⟩ := (radius_shell_distance_iff (center x j) (center x i)
      hj₀ hj.le t).mpr (by rw [hcomm]; exact ⟨le_max_right _ _, ht₂⟩)
    have hy : y ∈ region A B x i := by
      change lower A B x i ≤ radius (y-center x i) ∧ radius (y-center x i) ≤ upper A B x i
      rw [hy₃]
      exact ⟨le_max_left _ _, ht₁⟩
    exact (Set.disjoint_left.mp h) hy (show y ∈ region A B x j from ⟨hy₁, hy₂⟩)
  · rintro (h | h | h)
    all_goals
      refine Set.disjoint_left.mpr fun y hy hz => ?_
      obtain ⟨hy₁, hy₂⟩ := hy
      obtain ⟨hz₁, hz₂⟩ := hz
    · have ht := radius_triangle (center x i) y (center x j)
      rw [radius_distance_comm (center x i) y] at ht
      linarith
    · have ht := radius_triangle y (center x j) (center x i)
      rw [hcomm] at ht
      linarith
    · linarith [radius_triangle y (center x i) (center x j)]

theorem Valid.separated {x : Data s} (h : Valid A B x) (hA : 1 < A) (hB : 0 < B)
    {i j : Node s} (hij : i ≠ j) :
    upper A B x i + upper A B x j < radius (center x i-center x j) ∨
      radius (center x i-center x j) + upper A B x j < lower A B x i ∨
      radius (center x i-center x j) + upper A B x i < lower A B x j :=
  (disjoint_region_iff hA hB x i j).mp (h.disjoint hij)

theorem nested_trans (hA : 1 < A) (hB : 0 < B) {x : Data s} {i j k : Node s}
    (hij : Inside A B x i j) (hjk : Inside A B x j k) : Inside A B x i k := by
  unfold Inside at *
  linarith [radius_triangle (center x i) (center x j) (center x k), lower_lt_upper hA hB x j]

/-- Incomparable nodes have separated outer balls, including when both
are inside a common parent. -/
theorem sibling_separated (hA : 1 < A) (hB : 0 < B) {x : Data s} (h : Valid A B x)
    {i j : Node s} (hij : i ≠ j) (hi : ¬ Inside A B x i j) (hj : ¬ Inside A B x j i) :
    upper A B x i + upper A B x j < radius (center x i-center x j) := by
  refine (h.separated hA hB hij).resolve_right ?_
  simpa only [Inside, radius_distance_comm (center x j) (center x i), not_or] using And.intro hj hi

theorem sibling_margin (hA : 1 < A) (hB : 0 < B) {x : Data s} (h : Valid A B x)
    {i j : Node s} (hij : i ≠ j) (hi : ¬ Inside A B x i j) (hj : ¬ Inside A B x j i)
    {r t : ℝ} (hr : r ≤ A) (ht : t ≤ A) :
    r * size B x i + t * size B x j < radius (center x i-center x j) :=
  (add_le_add (mul_le_mul_of_nonneg_right hr (positive hB x i).le)
    (mul_le_mul_of_nonneg_right ht (positive hB x j).le)).trans_lt
      (sibling_separated hA hB h hij hi hj)

theorem parent_margin (hA : 1 < A) (hB : 0 < B) {x : Data s} {i j : Node s}
    (h : Inside A B x i j) {r : ℝ} (hr : r ≤ A) :
    radius (center x i-center x j) + r * size B x i < size B x j := by
  have hj : lower A B x j ≤ size B x j := by
    cases j with
    | inl j => exact (positive hB x (.inl j)).le
    | inr j => exact (div_lt_self (positive hB x (.inr j)) hA).le
  have hi := mul_le_mul_of_nonneg_right hr (positive hB x i).le
  exact ((add_le_add le_rfl hi).trans_lt h).trans_le hj

/-- The open gap misses a closed protection region exactly when the
radial intervals are separated. A reversed gap is empty. -/
theorem disjoint_gap_iff (hA : 1 < A) (hB : 0 < B) (x : Data s)
    (i : Chain s) (j : Fin (s.2.2 i)) (k : Node s) :
    Disjoint (gap A B x i j) (region A B x k) ↔
      lower A B x (.inr ⟨i,j.succ⟩) ≤ upper A B x (.inr ⟨i,j.castSucc⟩) ∨
      lower A B x (.inr ⟨i,j.succ⟩) ≤
        shellNear (radius (center x k - (x.2 i).1)) (lower A B x k) (upper A B x k) ∨
      radius (center x k - (x.2 i).1) + upper A B x k ≤ upper A B x (.inr ⟨i,j.castSucc⟩) := by
  let a := upper A B x (.inr ⟨i,j.castSucc⟩)
  let b := lower A B x (.inr ⟨i,j.succ⟩)
  let d := radius (center x k - (x.2 i).1)
  let L := shellNear d (lower A B x k) (upper A B x k)
  let U := d + upper A B x k
  change Disjoint (gap A B x i j) (region A B x k) ↔ b ≤ a ∨ b ≤ L ∨ U ≤ a
  have hlo := lower_nonneg hA hB x k
  have hlu := lower_lt_upper hA hB x k
  have hu : 0 < upper A B x k := hlo.trans_lt hlu
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hLU : L < U :=
    max_lt_iff.mpr ⟨by linarith, max_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨hab, hLb, haU⟩ := hn
    have hwidth : max a L < min b U :=
      max_lt_iff.mpr ⟨lt_min hab haU, lt_min hLb hLU⟩
    obtain ⟨t, ht₁, ht₂⟩ := exists_between hwidth
    have ht : t ∈ Icc L U :=
      ⟨((le_max_right a L).trans_lt ht₁).le, (ht₂.trans_le (min_le_right b U)).le⟩
    obtain ⟨y, hy₁, hy₂, hy₃⟩ :=
      (radius_shell_distance_iff (center x k) (x.2 i).1 hlo hlu.le t).mpr ht
    have hy : y ∈ gap A B x i j := by
      change a < radius (y - (x.2 i).1) ∧ radius (y - (x.2 i).1) < b
      rw [hy₃]
      exact ⟨(le_max_left a L).trans_lt ht₁, ht₂.trans_le (min_le_left b U)⟩
    exact Set.disjoint_left.mp h hy (show y ∈ region A B x k from ⟨hy₁, hy₂⟩)
  · intro h
    refine Set.disjoint_left.mpr fun y hy hz => ?_
    change a < radius (y - (x.2 i).1) ∧ radius (y - (x.2 i).1) < b at hy
    have ht : radius (y - (x.2 i).1) ∈ Icc L U :=
      (radius_shell_distance_iff (center x k) (x.2 i).1 hlo hlu.le _).mp ⟨y, hz.1, hz.2, rfl⟩
    rcases h with h | h | h
    · exact (hy.1.trans hy.2).not_ge h
    · exact hy.2.not_ge (h.trans ht.1)
    · exact hy.1.not_ge (ht.2.trans h)

private theorem measurable_radius_sub {X : Type*} [MeasurableSpace X] {f g : X → Point 2}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => radius (f x - g x)) := by
  have h : Continuous (radius : Point 2 → ℝ) := by
    unfold radius
    fun_prop
  exact h.measurable.comp (hf.sub hg)

theorem measurableSet_valid (hA : 1 < A) (hB : 0 < B) :
    MeasurableSet {x : Data s | Valid A B x} := by
  have hl (k : Node s) : Measurable (fun x : Data s => lower A B x k) := by
    cases k with
    | inl k => exact measurable_const
    | inr k => exact ((measurable_pi_apply (.inr k)).comp (measurable_size B)).div_const _
  have hu (k : Node s) : Measurable (fun x : Data s => upper A B x k) :=
    measurable_const.mul ((measurable_pi_apply k).comp (measurable_size B))
  have hc (k : Node s) : Measurable (fun x : Data s => center x k) :=
    (measurable_pi_apply k).comp measurable_center
  have hsep (i j : Node s) :
      MeasurableSet {x : Data s | i ≠ j → Disjoint (region A B x i) (region A B x j)} := by
    by_cases hij : i = j
    · simp [hij]
    · have he :
          {x : Data s | i ≠ j → Disjoint (region A B x i) (region A B x j)} =
            {x | Disjoint (region A B x i) (region A B x j)} := by
        ext x
        exact ⟨fun h => h hij, fun h _ => h⟩
      rw [he]
      simp only [disjoint_region_iff hA hB]
      have hd := measurable_radius_sub (hc i) (hc j)
      exact (measurableSet_lt ((hu i).add (hu j)) hd).union
        ((measurableSet_lt (hd.add (hu j)) (hl i)).union (measurableSet_lt (hd.add (hu i)) (hl j)))
  have hgap (i : Chain s) (j : Fin (s.2.2 i)) (k : Node s) :
      MeasurableSet {x : Data s | Disjoint (gap A B x i j) (region A B x k)} := by
    simp only [disjoint_gap_iff hA hB]
    have hd := measurable_radius_sub (hc k) (hc (.inr ⟨i,j.castSucc⟩))
    have hL : Measurable (fun x : Data s =>
        shellNear (radius (center x k - (x.2 i).1)) (lower A B x k) (upper A B x k)) :=
      measurable_const.max ((hd.sub (hu k)).max ((hl k).sub hd))
    exact (measurableSet_le (hl _) (hu _)).union
      ((measurableSet_le (hl _) hL).union (measurableSet_le (hd.add (hu k)) (hu _)))
  have he : {x : Data s | Valid A B x} =
      (⋂ i, ⋂ j, {x | i ≠ j → Disjoint (region A B x i) (region A B x j)}) ∩
      (⋂ i, ⋂ j, ⋂ k, {x | Disjoint (gap A B x i j) (region A B x k)}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨fun _ _ hij => h.disjoint hij, h.empty⟩,
      fun h => ⟨fun {_ _} => h.1 _ _, h.2⟩⟩
  rw [he]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter (hsep i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter (hgap i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram
end
