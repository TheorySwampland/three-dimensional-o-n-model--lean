module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.FirstStep
import Mathlib.Tactic.Positivity

/-! The step in magnetic coordinates is determined to quadratic order by
the projected first-order raw readings, the change of the letter drift,
and the variation of the projected multiplier at the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Asymptotics Filter Finset Meet
open scoped Topology

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w w' : ι → ℝ} {y : ι → X} {k : ℕ} {P : V →L[ℝ] E}
    {A B : ι → FormalMultilinearSeries ℝ X (X →L[ℝ] V)}
    {f f' : ι → FormalMultilinearSeries ℝ X X} {raw raw' q : ι → FormalMultilinearSeries ℝ X V}
    {φ : ι → FormalMultilinearSeries ℝ X E} {Y : ι → FormalMultilinearSeries ℝ E V}
    {g : ι → FormalMultilinearSeries ℝ E E} {d : ι → E}

theorem projected_first (c : Coordinates l w P raw f φ Y g) (y : ι → X) (s : ι) :
    jet φ 1 y s = P (jet (fun i => (Y i).comp (φ i)) 1 y s - origin (Y s)) := by
  simp only [jet_eq_sum, sum_range_succ, sum_range_zero, zero_add, term, c.center, _root_.zero_apply,
    FormalMultilinearSeries.comp_coeff_zero', origin, add_sub_cancel_left]
  exact c.project s 1 Nat.zero_lt_one _

theorem advance_of_first (c : Coordinates l w P raw f φ Y g)
    (h : Factor l w (fun s => (Y s).comp (φ s) - raw s) f A)
    (h' : Factor l w' (fun s => q s - raw' s) f' B)
    (hs : Small l y w) (hy : y =O[l] w) (hu : (fun s => origin (f s)) =O[l] w)
    (hn : ∀ᶠ s in l, 0 ≤ w' s) (hw : w' =O[l] w)
    (hr : (fun s => P (jet raw 1 y s - origin (raw' s))) =O[l] fun s => w s ^ 2)
    (ht : (fun s => jet f 1 y s - origin (f' s)) =O[l] fun s => w s ^ 2)
    (ha : (fun s => P.comp (origin (A s)) - P.comp (origin (B s))) =O[l] w)
    (hd : ∀ᶠ s in l, d s = P (origin (q s) - origin (Y s))) (hk : 1 ≤ k) :
    (fun s => jet φ k y s - d s) =O[l] error y (w + w') k 2 := by
  have he := h.first_projected h' c.letter hs hy hu hn hw ht ha
  have hl : (fun s => jet φ 1 y s - d s) =O[l] fun s => w s ^ 2 := by
    refine (he.add hr).congr' ?_ EventuallyEq.rfl
    filter_upwards [hd] with s hd'
    rw [hd', projected_first c]
    simp only [jet_eq_sum, term, origin, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
      sum_sub_distrib, map_sub]
    abel
  have hb := (c.column.tail hs.displacement hk).trans (hy.norm_left.pow 2)
  refine ((hb.add hl).congr_left fun _ => sub_add_sub_cancel _ _ _).trans ?_
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hs.nonneg, hn] with s h₁ h₂
  rw [Real.norm_of_nonneg (sq_nonneg _), error, Pi.add_apply]
  exact (pow_le_pow_left₀ h₁ (le_add_of_nonneg_right h₂) 2).trans
    (le_add_of_nonneg_left (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
