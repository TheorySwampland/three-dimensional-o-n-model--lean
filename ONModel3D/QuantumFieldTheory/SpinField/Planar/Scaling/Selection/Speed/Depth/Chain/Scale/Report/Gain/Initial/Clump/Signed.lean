module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A checked finite table pays for the rare untruncated signed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Meet.Reading (record project)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- All centered subboxes and the outer box pass the factor-two check. -/
def checked (p q : Letters A) (m : ℕ) (x : Word A m) : Prop :=
  ∀ n (hn : n ≤ m), project (Critical.Cut.box_subset hn) x ∉ (record p q (box n)).bad (Real.log 2)

def badWord (p q : Letters A) (m : ℕ) (T : Word A m → ℝ) (θ t : ℝ) : Set (Word A m) :=
  {x | θ < |Real.log (entries p (box m) x / entries q (box m) x)| ∨ t < |T x|}

omit [Fintype A] in
private theorem cylinder_sum (p : Letters A) (n : ℕ) (V : Finset (Word A n)) :
    p.toMeasure.real (cylinder (box n) (V : Set (Word A n))) = ∑ x ∈ V, entries p (box n) x :=
  (sum_measureReal_preimage_singleton (μ := p.toMeasure) V
    (f := (box n).restrict (π := fun _ : Site => A))
    (fun x _ => Meet.Reading.measurable_event (box n) x) (fun _ _ => measure_ne_top _ _)).symm

omit [MeasurableSingletonClass A] in
private theorem full_checked {p q : Letters A} {m : ℕ} {x : Word A m} (hx : checked p q m x) :
    0 < entries p (box m) x ∧ 0 < entries q (box m) x ∧
      |Real.log (entries p (box m) x / entries q (box m) x)| ≤ Real.log 2 := by
  have he : project (Critical.Cut.box_subset (le_rfl : m ≤ m)) x = x := rfl
  have hb := hx m le_rfl
  rw [he] at hb
  by_contra h
  apply hb
  exact mem_filter.mpr ⟨mem_univ _, h⟩

private theorem bad_table {p q : Letters A} {a m : ℕ} {d : ℝ}
    (hd : distance 2 a p q ≤ d) {n : ℕ} (hn : n ≤ m) :
    let V := ((show Finset (Word A n) from (record p q (box n)).bad (Real.log 2)) : Set (Word A n))
    p.toMeasure.real (cylinder (box n) V) + q.toMeasure.real (cylinder (box n) V) ≤
      (2 / (Real.log 2 / 4) ^ 2) * ((1 + (m : ℝ)) ^ a * d) ^ 2 := by
  let P := record p q (box n)
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog' : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  let W : Finset (Word A n) := P.bad (Real.log 2)
  change p.toMeasure.real (cylinder (box n) (W : Set (Word A n))) +
    q.toMeasure.real (cylinder (box n) (W : Set (Word A n))) ≤ _
  rw [cylinder_sum, cylinder_sum, ← sum_add_distrib]
  change P.mass (Real.log 2) ≤ _
  have hd₀ := (distance_nonneg 2 a p q).trans hd
  have hm : P.moment 2 ≤ ((1 + (m : ℝ)) ^ a * d) ^ 2 := by
    refine (moment_le (by decide : 0 < (2 : ℕ)) a p q n).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (distance_nonneg 2 a p q))
      (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (add_le_add (le_refl (1 : ℝ)) (Nat.cast_le.mpr hn)) a) hd
        (distance_nonneg 2 a p q) (by positivity)) 2
  calc
    _ ≤ (2 * P.moment 2) / (Real.log 2 / 4) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact P.mass_bound hlog.le hlog' 2)
    _ ≤ (2 * ((1 + (m : ℝ)) ^ a * d) ^ 2) / (Real.log 2 / 4) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two) (sq_nonneg _)
    _ = _ := by ring

/-- Charge both laws using only the first absolute moment under the
reference law on the checked part of the table. -/
theorem bad_bound {p q : Letters A} {a m : ℕ} {d θ t B : ℝ}
    (hd : distance 2 a p q ≤ d) (hθ : Real.log 2 ≤ θ) (ht : 0 < t)
    (T : Word A m → ℝ)
    (hT : ∑ x ∈ univ.filter (checked p q m), entries q (box m) x * |T x| ≤ B) :
    let V := cylinder (box m) (badWord p q m T θ t)
    p.toMeasure.real V + q.toMeasure.real V ≤
      (2 / (Real.log 2 / 4) ^ 2) * (1 + (m : ℝ)) * ((1 + (m : ℝ)) ^ a * d) ^ 2 + 3 * B / t := by
  let U := ⋃ n ∈ range (m + 1), cylinder (α := fun _ : Site => A) (box n)
    ((show Finset (Word A n) from (record p q (box n)).bad (Real.log 2)) : Set (Word A n))
  let W := univ.filter (fun x => checked p q m x ∧ t < |T x|)
  let V := cylinder (α := fun _ : Site => A) (box m) (W : Set (Word A m))
  have hsub : cylinder (box m) (badWord p q m T θ t) ⊆ U ∪ V := by
    intro y hy
    let x : Word A m := (box m).restrict y
    by_cases hU : y ∈ U
    · exact Or.inl hU
    have hx : checked p q m x := by
      intro n hn he
      apply hU
      exact Set.mem_iUnion₂.mpr ⟨n, mem_range.mpr (by omega), he⟩
    refine Or.inr (mem_filter.mpr ⟨mem_univ _, hx, ?_⟩)
    exact (show θ < |Real.log (entries p (box m) x / entries q (box m) x)| ∨ t < |T x|
      from hy).resolve_left (not_lt_of_ge ((full_checked hx).2.2.trans hθ))
  have hU : p.toMeasure.real U + q.toMeasure.real U ≤
      (2 / (Real.log 2 / 4) ^ 2) * (1 + (m : ℝ)) * ((1 + (m : ℝ)) ^ a * d) ^ 2 := by
    refine (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)).trans ?_
    rw [← sum_add_distrib]
    refine (sum_le_sum (fun n hn => bad_table hd (Nat.le_of_lt_succ (mem_range.mp hn)))).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    ring
  have hW : ∑ x ∈ W, entries q (box m) x * |T x| ≤ B :=
    (sum_le_sum_of_subset_of_nonneg
      (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)
      (fun _ _ _ => mul_nonneg measureReal_nonneg (abs_nonneg _))).trans hT
  have hV : p.toMeasure.real V + q.toMeasure.real V ≤ 3 * B / t := by
    unfold V
    rw [cylinder_sum, cylinder_sum, ← sum_add_distrib, le_div_iff₀ ht, sum_mul]
    refine (sum_le_sum (g := fun x => 3 * (entries q (box m) x * |T x|)) (fun x hx => ?_)).trans ?_
    · obtain ⟨_, hx, htail⟩ := mem_filter.mp hx
      obtain ⟨hp, hq, hlog⟩ := full_checked hx
      have hratio : entries p (box m) x ≤ 2 * entries q (box m) x := by
        apply (div_le_iff₀ hq).mp
        exact (Real.log_le_log_iff (div_pos hp hq) (by norm_num)).mp ((le_abs_self _).trans hlog)
      have hsum : entries p (box m) x + entries q (box m) x ≤ 3 * entries q (box m) x := by
        linarith only [hratio]
      calc
        _ ≤ (3 * entries q (box m) x) * |T x| :=
          mul_le_mul hsum htail.le ht.le (mul_nonneg (by norm_num) hq.le)
        _ = 3 * (entries q (box m) x * |T x|) := by ring
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hW (by norm_num)
  have hle (P : Letters A) : P.toMeasure.real (cylinder (box m) (badWord p q m T θ t)) ≤
      P.toMeasure.real U + P.toMeasure.real V :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact (add_le_add (hle p) (hle q)).trans ((by
    rw [add_add_add_comm]
    exact add_le_add hU hV))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
