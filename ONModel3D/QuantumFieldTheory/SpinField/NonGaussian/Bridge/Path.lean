module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.History

/-! A path is recorded in chronological order. The active site is supplied
separately to `run`, so a list of length `n` reads exactly `n` stays and
`n` jumps. In particular concatenation does not charge a stay at a cut
twice. This is the prefix convention of `non-gaussianity/height/stop.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type}

/-- The last site of the nonempty word `a :: w`. -/
def finish (a : I) : List I → I
  | [] => a
  | j :: w => finish j w

@[simp] theorem finish_nil (a : I) : finish a [] = a := rfl

@[simp] theorem finish_cons (a j : I) (w : List I) : finish a (j :: w) = finish j w := rfl

theorem finish_append (a : I) (u v : List I) :
    finish a (u ++ v) = finish (finish a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons j w ih => exact ih j

theorem finish_mem (a : I) (w : List I) : finish a w ∈ a :: w := by
  induction w generalizing a with
  | nil => exact List.mem_cons_self
  | cons j w ih => exact List.mem_cons_of_mem a (ih j)

theorem finish_last (a : I) (w : List I) : (a :: w).getLast? = some (finish a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons j w ih => exact ih j

/-- Splitting a countable sum of spatial words at the first step. -/
theorem tsum_list [Fintype I] (f : List I → ℝ≥0∞) :
    (∑' w, f w) = f [] + ∑ j, ∑' w, f (j :: w) := by
  let e : Unit ⊕ (I × List I) ≃ List I :=
    { toFun := Sum.elim (fun _ => []) (fun p => p.1 :: p.2)
      invFun := fun w => match w with
        | [] => .inl ()
        | j :: v => .inr (j,v)
      left_inv := by rintro (⟨⟩ | ⟨j,v⟩) <;> rfl
      right_inv := by rintro (_ | ⟨j,v⟩) <;> rfl }
  rw [← e.tsum_eq f,Summable.tsum_sum (CompleteLattice.summable) (CompleteLattice.summable),
    tsum_fintype,tsum_prod',tsum_fintype]
  simp [e]

variable [Fintype E] [DecidableEq I] (g : Graph I E)

/-- The integral of a nonnegative test on arrival after the indicated
jumps, with the product of the bare arrow rates. No partition functions
or endpoint factors are included here. -/
def run (a : I) : List I → (History I → ℝ≥0∞) → History I → ℝ≥0∞
  | [], f, h => f h
  | j :: w, f, h => ENNReal.ofReal (g.jump a j) * hold a (run j w f) h

@[simp] theorem run_nil (a : I) (f : History I → ℝ≥0∞) (h : History I) :
    run g a [] f h = f h := rfl

theorem run_cons (a j : I) (w : List I) (f : History I → ℝ≥0∞) (h : History I) :
    run g a (j :: w) f h = ENNReal.ofReal (g.jump a j) * hold a (run g j w f) h := rfl

theorem run_append (a : I) (u v : List I) (f : History I → ℝ≥0∞) :
    run g a (u ++ v) f = run g a u (run g (finish a u) v f) := by
  induction u generalizing a with
  | nil => rfl
  | cons j w ih =>
    funext h
    rw [List.cons_append,run_cons,run_cons,ih,finish_cons]

theorem measurable_run (a : I) (w : List I) {f : History I → ℝ≥0∞} (hf : Measurable f) :
    Measurable (run g a w f) := by
  induction w generalizing a with
  | nil => exact hf
  | cons j w ih => exact (measurable_hold a (ih j)).const_mul _

@[simp] theorem run_zero (a : I) (w : List I) (h : History I) :
    run g a w (fun _ => 0) h = 0 := by
  induction w generalizing a h with
  | nil => rfl
  | cons j w ih =>
    rw [run_cons,show run g j w (fun _ => 0) = (fun _ => 0) from funext (ih j),
      hold_zero,mul_zero]

theorem run_const_mul (a : I) (w : List I) (c : ℝ≥0∞) {f : History I → ℝ≥0∞}
    (hf : Measurable f) (h : History I) :
    run g a w (fun u => c * f u) h = c * run g a w f h := by
  induction w generalizing a h with
  | nil => rfl
  | cons j w ih =>
    rw [run_cons,run_cons,funext (ih j),hold_const_mul _ _ (measurable_run _ _ _ hf),
      mul_left_comm]

theorem run_add (a : I) (w : List I) {f : History I → ℝ≥0∞}
    (hf : Measurable f) (k : History I → ℝ≥0∞) (h : History I) :
    run g a w (fun u => f u + k u) h = run g a w f h + run g a w k h := by
  induction w generalizing a h with
  | nil => rfl
  | cons j w ih =>
    rw [run_cons,run_cons,run_cons,funext (ih j),hold_add _ (measurable_run _ _ _ hf),mul_add]

theorem run_tsum {α : Type*} [Countable α] (a : I) (w : List I)
    {f : α → History I → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (h : History I) :
    run g a w (fun u => ∑' i, f i u) h = ∑' i, run g a w (f i) h := by
  induction w generalizing a h with
  | nil => rfl
  | cons j w ih =>
    simp only [run_cons,funext (ih j),hold_tsum _ (fun i => measurable_run g j w (hf i)),
      ENNReal.tsum_mul_left]

/-- The basic order comparison on the reachable histories. It retains
all previous tables and gives the exact original table at unvisited sites. -/
theorem run_mono (a : I) (w : List I) {h : History I} (hh : 0 ≤ h 0)
    {f k : History I → ℝ≥0∞}
    (he : ∀ u, 0 ≤ u 0 → u 0 ≤ h 0 → earlier w.length u = h →
      (∀ i ∉ (a :: w).dropLast, u 0 i = h 0 i) → f u ≤ k u) :
    run g a w f h ≤ run g a w k h := by
  induction w generalizing a h with
  | nil => exact he h hh le_rfl rfl (fun _ _ => rfl)
  | cons j w ih =>
    rw [run_cons,run_cons]
    apply mul_le_mul_right
    apply hold_mono
    intro t ht
    refine ih j (record_nonneg (a := a) hh ht.1.le) ?_
    intro u hu hu' hu'' hs
    refine he u hu (hu'.trans (record_le ht.2.le)) ?_ ?_
    · rw [List.length_cons,Nat.add_comm,earlier_add,hu'',earlier_succ_record,earlier_zero]
    · intro i hi
      have hn : i ≠ a ∧ i ∉ (j :: w).dropLast := by
        simpa only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.mem_cons, not_or] using hi
      rw [hs i hn.2,record_zero,Function.update_of_ne hn.1]

/-- A continuation which reads only the final table can forget the
history before the cut. The available time at the cut is unchanged. -/
theorem run_present (a : I) (w : List I) {f : History I → ℝ≥0∞}
    (hf : ∀ h k : History I, h 0 = k 0 → f h = f k)
    (h k : History I) (hk : h 0 = k 0) :
    run g a w f h = run g a w f k := by
  induction w generalizing a h k with
  | nil => exact hf h k hk
  | cons j w ih =>
    rw [run_cons,run_cons,hold,hold,hk]
    exact congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioo
      fun t _ => ih j _ _ (by simp only [record_zero,hk]))

variable [Fintype I]

/-- Include the final stay even when the two labels are at the same site. -/
def terminal (b : I) : History I → ℝ≥0∞ :=
  hold b (fun h => ENNReal.ofReal (vacuum g (h 0)))

theorem terminal_present (b : I) (h k : History I) (hk : h 0 = k 0) :
    terminal g b h = terminal g b k := by
  simp only [terminal,hold,record_zero,hk]

/-- Spatial word mass, with both endpoints in the word and only the
starting vacuum divided out. All holding variables are integrated out. -/
def ordinary (q : I → ℝ) (a b : I) : List I → ℝ≥0∞
  | [] => 0
  | i :: w => if i = a ∧ finish i w = b then
      run g i w (terminal g b) (initial q) / ENNReal.ofReal (vacuum g q) else 0

/-- Integrate a test of the arrival record at `j`. The word `u` lists
exactly the sites before this arrival. Neither a sink nor the duration
of the new visit appears in this operator. -/
def arrival (q : I → ℝ) (a j : I) (u : List I) (F : History I → ℝ≥0∞) : ℝ≥0∞ :=
  if (u ++ [j]).head? = some a then
    run g a (u ++ [j]).tail (fun h => F h * ENNReal.ofReal (vacuum g (h 0))) (initial q) /
      ENNReal.ofReal (vacuum g q)
  else 0

private theorem terminal_cancel (b j : I) (v : List I) (h : History I) :
    ordinary g (h 0) j b (j :: v) * ENNReal.ofReal (vacuum g (h 0)) =
      if finish j v = b then run g j v (terminal g b) h else 0 := by
  rw [ordinary]
  by_cases hv : finish j v = b
  · rw [ite_eq_left ⟨rfl,hv⟩,ite_eq_left hv,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (vacuum_pos _ _)).ne'
        ENNReal.ofReal_ne_top]
    exact run_present g j v (terminal_present g b) _ _ rfl
  · simp [hv]

/-- The same prefix carries every possible new endpoint. In particular,
`j` may already equal `b` and the continuation can still be nonempty. -/
theorem ordinary_split (q : I → ℝ) (a b : I) (u : List I) (j : I) (v : List I) :
    ordinary g q a b (u ++ j :: v) =
      arrival g q a j u (fun h => ordinary g (h 0) j b (j :: v)) := by
  unfold arrival
  simp only [terminal_cancel]
  cases u with
  | nil =>
    by_cases hj : j = a
    · subst a
      simp only [List.nil_append,List.head?_cons,List.tail_cons,ite_true,run_nil,ordinary,
        true_and]
      split <;> simp_all
    · simp [ordinary,hj]
  | cons i u =>
    by_cases hi : i = a
    · subst i
      have ha : u ++ j :: v = (u ++ [j]) ++ v := by simp
      have he : finish a (u ++ [j]) = j := by rw [finish_append]; rfl
      simp only [List.cons_append,List.head?_cons,List.tail_cons,ordinary,ite_true,true_and,
        ha,run_append g a (u ++ [j]) v,finish_append a (u ++ [j]),he]
      by_cases hv : finish j v = b <;> simp [hv]
    · simp [ordinary,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
