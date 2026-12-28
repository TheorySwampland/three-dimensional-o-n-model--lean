module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation

/-! Erase the ghost after the field clock has run out. A terminal
reading is retained throughout the word, including the final stay.
The erased coordinate is still zero when that reading is evaluated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open Weak (ghost ghost_jump)
open Source (table)
open Twist.Row.Removal.Erase (record_table vacuum_table finish_map words)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)

theorem run_read (F : (Option I → ℝ) → ℝ≥0∞) (b a : I) (w : List I)
    (u : History (Option I)) (v : History I) (he : u 0 = table (v 0) 0) :
    run (ghost G S hh) (some a) (w.map some) (Marked.endCost (ghost G S hh) (some b) F) u =
      run G a w (Marked.endCost G b fun p => F (table p 0)) v := by
  induction w generalizing a u v with
  | nil =>
    rw [List.map_nil,run_nil,run_nil,Marked.endCost,Marked.endCost,hold,hold,he,
      show table (v 0) 0 (some b) = v 0 b from rfl]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by
      simp only [Marked.cost,Bridge.record_zero,he,record_table,vacuum_table]
  | cons j w ih =>
    rw [List.map_cons,run_cons,run_cons,ghost_jump,hold,hold,he,
      show table (v 0) 0 (some a) = v 0 a from rfl]
    exact congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioo fun t _ =>
      ih j (record (some a) u t) (record a v t)
        (by rw [Bridge.record_zero,Bridge.record_zero,he,record_table]))

theorem touches (F : (Option I → ℝ) → ℝ≥0∞) {a : Option I} {w : List (Option I)} (u : History (Option I))
    (hz : u 0 none = 0) (hn : none ∈ a :: w) :
    run (ghost G S hh) a w (Marked.endCost (ghost G S hh) (finish a w) F) u = 0 := by
  induction w generalizing a u with
  | nil =>
    have ha : a = none := (List.mem_singleton.mp hn).symm
    simp [ha,Marked.endCost,hold,hz]
  | cons j w ih =>
    by_cases ha : a = none
    · simp [ha,run_cons,hold,hz]
    have hn' := (List.mem_cons.mp hn).resolve_left (Ne.symm ha)
    have h' (t : ℝ) : run (ghost G S hh) j w (Marked.endCost (ghost G S hh) (finish j w) F)
        (record a u t) = 0 := by
      exact ih (a := j) (record a u t) (by rw [Bridge.record_zero,Function.update_of_ne (Ne.symm ha),hz]) hn'
    simp [run_cons,hold,h']

theorem read_map (p : I → ℝ) (a b : I) (F : (Option I → ℝ) → ℝ≥0∞) (w : List I) :
    Marked.read (ghost G S hh) (table p 0) (some a) (some b) F (w.map some) =
      Marked.read G p a b (fun r => F (table r 0)) w := by
  cases w with
  | nil => rfl
  | cons j w =>
    simp only [List.map_cons,Marked.read,finish_map,Option.some.injEq,vacuum_table,
      run_read G S hh F b j w (initial (table p 0)) (initial p) rfl]

theorem read_zero {q : Option I → ℝ} (hr : q none = 0)
    (a b : Option I) (F : (Option I → ℝ) → ℝ≥0∞) {w : List (Option I)} (hn : none ∈ w) :
    Marked.read (ghost G S hh) q a b F w = 0 := by
  cases w with
  | nil => rfl
  | cons j w =>
    rw [Marked.read]
    split
    · rename_i he
      rw [← he.2,touches G S hh F (initial q) hr hn,ENNReal.zero_div]
    rfl

theorem total {q : Option I → ℝ} (hr : q none = 0) (a b : I)
    (F : (Option I → ℝ) → ℝ≥0∞) :
    Marked.total (ghost G S hh) q (some a) (some b) F =
      Marked.total G (q ∘ some) a b (fun r => F (table r 0)) := by
  have hi : Function.Injective (List.map (some : I → Option I)) :=
    List.map_injective_iff.mpr (Option.some_injective I)
  let L := Marked.read (ghost G S hh) q (some a) (some b) F
  refine (hi.tsum_eq (f := L) ?_).symm.trans (tsum_congr fun w => ?_)
  · intro w hw
    exact words fun hn => hw (read_zero G S hh hr (some a) (some b) F hn)
  · have he : table (q ∘ some) 0 = q := by
      funext i
      cases i with
      | none => exact hr.symm
      | some _ => rfl
    have h := read_map G S hh (q ∘ some) a b F w
    rw [he] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase
