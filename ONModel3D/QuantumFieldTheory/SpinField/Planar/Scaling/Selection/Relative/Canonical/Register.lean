module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Shift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Close a matrix of measured derivatives under all subsequent
directional differentiations. A label is the initial row together
with the finite word already read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Canonical

open Terminal Shift

variable {ι : Type}

def seed (y : ι → ι → List ι → ℂ) (i : ι) : List ι → ℂ
  | [] => 0
  | j :: w => y i j w

def register (y : ι → ι → List ι → ℂ) : Observation ι (ι × List ι) where
  seed u := seed y u.1 u.2
  shift u j := (u.1,u.2 ++ [j])
  row i := (i,[])

theorem append (y : ι → ι → List ι → ℂ) (i : ι) (u w : List ι) :
    w.foldl (register y).shift (i,u) = (i,u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons j w ih =>
    rw [List.foldl_cons]
    change w.foldl (register y).shift (i,u ++ [j]) = _
    rw [ih,List.append_assoc,List.singleton_append]

theorem read (y : ι → ι → List ι → ℂ) (i j : ι) (w : List ι) :
    (register y).seed (w.foldl (register y).shift ((register y).shift ((register y).row i) j)) =
      y i j w := by
  change (register y).seed (w.foldl (register y).shift (i,[j])) = _
  rw [append]
  rfl

theorem prepend {C : ℝ} {y : List ι → ℂ} (hc : 0 < C) (hy : Estimate C y) (u : List ι) :
    ∃ D > (0:ℝ), Estimate D (fun w => y (u ++ w)) := by
  let A := mass C 1 u.length
  have ha : 0 < A := mass_pos hc _ _
  let D := max (C/A) (2*C)
  have hd : 0 < D := lt_max_of_lt_left (div_pos hc ha)
  refine ⟨D,hd,fun w => ?_⟩
  have ht := mul_le_mul_of_nonneg_left (hy (u ++ w)) ha.le
  rw [List.length_append] at ht
  have he := (le_div_iff₀' ha).mpr (ht.trans (scaled hc 1 u.length w.length))
  refine he.trans ?_
  calc
    _ = (C/A) * (2*C)^w.length * w.length.factorial := by ring
    _ ≤ D * D^w.length * w.length.factorial := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
        (by positivity) hd.le) (by positivity)
    _ = _ := by ring

theorem rows [Fintype ι] {y : ι → ι → List ι → ℂ}
    (h : ∀ i j, ∃ C > (0:ℝ), Estimate C (y i j)) (i : ι) :
    ∃ D > (0:ℝ), Estimate D (seed y i) := by
  choose C hc hw using h i
  let D := 1 + ∑ j, C j
  have hs : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hc j).le
  have hd : 1 ≤ D := le_add_of_nonneg_right hs
  have hd' := zero_lt_one.trans_le hd
  refine ⟨D,hd',fun w => ?_⟩
  cases w with
  | nil => rw [seed,norm_zero]; positivity
  | cons j w =>
    have hj : C j ≤ D := (Finset.single_le_sum (f := C) (fun k _ => (hc k).le)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
    rw [seed,List.length_cons]
    exact (hw j w).trans (mul_le_mul
      ((pow_le_pow_left₀ (hc j).le hj _).trans (pow_le_pow_right₀ hd (Nat.le_succ _)))
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _))) (by positivity) (by positivity))

theorem one_loss [Fintype ι] {y : ι → ι → List ι → ℂ}
    (h : ∀ i j, ∃ C > (0:ℝ), Estimate C (y i j)) : Scale.OneLoss (register y) := by
  apply Shift.one_loss
  rintro ⟨i,u⟩
  obtain ⟨C,hc,hy⟩ := rows h i
  obtain ⟨D,hd,hw⟩ := prepend hc hy u
  exact ⟨D,hd,fun w => by rw [append]; exact hw w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Canonical
end
