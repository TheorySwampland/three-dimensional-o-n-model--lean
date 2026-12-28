module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Path
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Screen

/-! Erasure through the full word measure. The extra vertex has no
holding time. On every surviving word the physical jumps, terminal
vacuum and all initial radii agree with the original graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Erase

open MeasureTheory NonGaussian Budget Bridge
open Scaling.Thermal.Length
open Weak (ghost erase ghost_jump vacuum_erase)
open Source (table table_erase)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)

omit [Fintype I] in
theorem record_table (q : I → ℝ) (a : I) (t : ℝ) :
    Function.update (table q 0) (some a) t = table (Function.update q a t) 0 := by
  funext i
  cases i with
  | none => simp [table]
  | some i =>
    by_cases hi : i = a
    · subst i; simp [table]
    simp [table,hi]

theorem vacuum_table (q : I → ℝ) :
    vacuum (ghost G S hh) (table q 0) = vacuum G q := by
  have he := vacuum_erase G S hh (table q 0)
  rw [table_erase] at he
  exact he

theorem run_table (b a : I) (w : List I) (u : History (Option I)) (v : History I)
    (he : u 0 = table (v 0) 0) :
    run (ghost G S hh) (some a) (w.map some) (terminal (ghost G S hh) (some b)) u =
      run G a w (terminal G b) v := by
  induction w generalizing a u v with
  | nil =>
    rw [List.map_nil,run_nil,run_nil,terminal,terminal,hold,hold,he,
      show table (v 0) 0 (some b) = v 0 b from rfl]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by
      simp only [Bridge.record_zero,he,record_table,vacuum_table]
  | cons j w ih =>
    rw [List.map_cons,run_cons,run_cons,ghost_jump,hold,hold,he,
      show table (v 0) 0 (some a) = v 0 a from rfl]
    exact congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioo fun t _ =>
      ih j (record (some a) u t) (record a v t) (by rw [Bridge.record_zero,Bridge.record_zero,he,record_table]))

omit [Fintype I] [DecidableEq I] in
theorem finish_map (a : I) (w : List I) :
    finish (some a) (w.map some) = some (finish a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons j w ih => exact ih j

theorem ordinary_map (q : I → ℝ) (v : ℝ) (a b : I) (w : List I) :
    ordinary (ghost G S hh) (erase * table q v) (some a) (some b) (w.map some) =
      ordinary G q a b w := by
  rw [table_erase]
  cases w with
  | nil => rfl
  | cons j w =>
    simp only [List.map_cons,ordinary,finish_map,Option.some.injEq,vacuum_table,
      run_table G S hh b j w (initial (table q 0)) (initial q) rfl]

theorem dead {a : Option I} {w : List (Option I)} (u : History (Option I))
    (hz : u 0 none = 0) (hn : none ∈ a :: w) :
    run (ghost G S hh) a w (terminal (ghost G S hh) (finish a w)) u = 0 := by
  induction w generalizing a u with
  | nil =>
    have ha : a = none := (List.mem_singleton.mp hn).symm
    simp [ha,terminal,hold,hz]
  | cons j w ih =>
    by_cases ha : a = none
    · simp [ha,run_cons,hold,hz]
    have hn' := (List.mem_cons.mp hn).resolve_left (Ne.symm ha)
    have h' (t : ℝ) : run (ghost G S hh) j w (terminal (ghost G S hh) (finish j w))
        (record a u t) = 0 := by
      exact ih (a := j) (record a u t) (by rw [Bridge.record_zero,Function.update_of_ne (Ne.symm ha),hz]) hn'
    simp [run_cons,hold,h']

theorem ordinary_zero (q : I → ℝ) (v : ℝ) (a b : I) {w : List (Option I)}
    (hn : none ∈ w) :
    ordinary (ghost G S hh) (erase * table q v) (some a) (some b) w = 0 := by
  cases w with
  | nil => rfl
  | cons j w =>
    rw [table_erase,ordinary]
    split
    · rename_i he
      rw [← he.2,dead G S hh _ rfl hn,ENNReal.zero_div]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem words {w : List (Option I)} (hw : none ∉ w) :
    w ∈ Set.range (List.map (some : I → Option I)) := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons j w ih =>
    obtain ⟨h,h'⟩ := List.ne_and_not_mem_of_not_mem_cons hw
    obtain ⟨v,rfl⟩ := ih h'
    cases j with
    | none => exact (h rfl).elim
    | some j => exact ⟨j::v,rfl⟩

/-- Any word test lifts, with arbitrary values on words that contain
the deleted vertex. -/
theorem lift (q : I → ℝ) (v : ℝ) (a b : I)
    (W : List (Option I) → ℝ≥0∞) (V : List I → ℝ≥0∞)
    (he : ∀ w, W (w.map some) = V w) :
    (∑' w, W w * ordinary (ghost G S hh) (erase * table q v) (some a) (some b) w) =
      ∑' w, V w * ordinary G q a b w := by
  have hi : Function.Injective (List.map (some : I → Option I)) :=
    List.map_injective_iff.mpr (Option.some_injective I)
  let L := fun w => W w * ordinary (ghost G S hh) (erase * table q v) (some a) (some b) w
  refine (hi.tsum_eq (f := L) ?_).symm.trans ?_
  · intro w hw
    change L w ≠ 0 at hw
    refine words fun hn => hw ?_
    unfold L
    rw [ordinary_zero G S hh q v a b hn,mul_zero]
  exact tsum_congr fun w => by unfold L; rw [ordinary_map,he]

omit [Fintype I] [DecidableEq I] in
theorem first_map (u v : Option I → Prop) (w : List I) :
    Height.First u v (w.map some) ↔ Height.First (u ∘ some) (v ∘ some) w := by
  induction w with
  | nil => exact Iff.rfl
  | cons j w ih => simp only [List.map_cons,Height.first_cons,Function.comp_apply,ih]

variable {Ω : Type} {loc : I → Site} {loc' : Option I → Site}
    {K A r : ℝ} {F D : Segment → Ω → Height.Wave.Space → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem weight_map (he : ∀ i, loc' (some i) = loc i) (L : List Segment)
    (b : I) (w : List I) (ω : Ω) :
    Height.weight r L (Height.test loc' K A F D) (some b) (w.map some) ω =
      Height.weight r L (Height.test loc K A F D) b w ω := by
  have hm (s : Segment) : ω ∈ Height.test loc' K A F D s (some b) (w.map some) ↔
      ω ∈ Height.test loc K A F D s b w := by
    simp only [Height.test,Set.mem_ofPred_eq,Height.screen,first_map,Function.comp_def,he]
  unfold Height.weight
  congr 1
  exact List.map_congr_left fun s _ => by rw [hm s]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem total (q : I → ℝ) (v : ℝ) (a : I) (T : Finset I)
    (he : ∀ i, loc' (some i) = loc i) (L : List Segment) :
    Height.total μ (T.image some)
      (ordinary (ghost G S hh) (erase * table q v) (some a))
      (Height.weight r L (Height.test loc' K A F D)) =
    Height.total μ T (ordinary G q a) (Height.weight r L (Height.test loc K A F D)) := by
  unfold Height.total
  rw [Finset.sum_image (Option.some_injective I).injOn]
  refine Finset.sum_congr rfl fun b _ => lift G S hh q v a b _ _ ?_
  exact fun w => lintegral_congr fun ω => weight_map he L b w ω

/-- Identical unnormalized masses at every stage, including both
endpoints and an arbitrary initial segment of the schedule. -/
theorem mass (q : I → ℝ) (v : ℝ) (a : I) (P : Site → I) (Y : Finset Site)
    (he : ∀ i, loc' (some i) = loc i) (L : List Segment) (j : ℕ) :
    Height.mass μ (Y.image (some ∘ P))
      (ordinary (ghost G S hh) (erase * table q v) (some a))
      r L (Height.test loc' K A F D) j =
    Height.mass μ (Y.image P) (ordinary G q a) r L (Height.test loc K A F D) j := by
  rw [← Finset.image_image]
  exact total G S hh q v a _ he (L.take j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Erase
