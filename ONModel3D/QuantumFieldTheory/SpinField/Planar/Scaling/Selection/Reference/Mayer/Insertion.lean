module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm.Bound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Interchanging two successive insertions preserves the logarithm,
since the imaginary parts of the two local logarithms add to less
than π in absolute value. Thus any particular object may be inserted
last when estimating the coefficients containing it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer

open Finset Logarithm
open scoped Classical

variable {I : Type*} {G : Gas I} {a : I → ℂ} {s : Finset I} {w : I → ℝ}
    {i j : I} {rank : I → ℕ}

private theorem increment_bound (hi : i ∉ s) (h : G.Small a w (insert i s)) :
    ‖Complex.log (G.partition a (insert i s) / G.partition a s)‖ ≤ 3 / 4 := by
  let order (x : I) := if x = i then 1 else 0
  have he : before order (insert i s) i = s := by
    ext x
    by_cases hx : x = i
    · subst x
      simp [before,hi]
    simp [before,order,hx]
  have hb := half order h (mem_insert_self i s)
  rw [ratio,he] at hb
  have hm := Complex.norm_log_one_add_half_le_self hb
  rw [add_sub_cancel] at hm
  linarith only [hb,hm]

private theorem exchange (hi : i ∉ s) (hj : j ∉ insert i s)
    (h : G.Small a w (insert j (insert i s))) :
    Complex.log (G.partition a (insert j (insert i s)) / G.partition a (insert i s)) +
      Complex.log (G.partition a (insert i s) / G.partition a s) =
      Complex.log (G.partition a (insert j (insert i s)) / G.partition a s) := by
  have hu := h.restrict (subset_insert j (insert i s))
  have hv := hu.restrict (subset_insert i s)
  let z := G.partition a (insert j (insert i s)) / G.partition a (insert i s)
  let y := G.partition a (insert i s) / G.partition a s
  have hz : ‖Complex.log z‖ ≤ 3 / 4 := increment_bound hj h
  have hy : ‖Complex.log y‖ ≤ 3 / 4 := increment_bound hi hu
  have hh : |(Complex.log z + Complex.log y).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt ((norm_add_le _ _).trans_lt
      (by linarith only [hz,hy,Real.pi_gt_three]))
  have hm := Complex.log_exp (abs_lt.mp hh).1 (abs_lt.mp hh).2.le
  change Complex.log z + Complex.log y = _
  rw [← hm,Complex.exp_add,Complex.exp_log (show z ≠ 0 from div_ne_zero h.nonzero hu.nonzero),
    Complex.exp_log (show y ≠ 0 from div_ne_zero hu.nonzero hv.nonzero)]
  unfold z y
  rw [div_mul_div_cancel₀ hu.nonzero]

theorem insertion (hi : i ∉ s) (hr : Set.InjOn rank ↑(insert i s))
    (h : G.Small a w (insert i s)) :
    value G rank a (insert i s) = Complex.log (G.partition a (insert i s) / G.partition a s)
      + value G rank a s := by
  induction s using Finset.induction_on_max_value rank with
  | empty => exact step hi (by simp)
  | insert j s hj hl ih =>
    have ht : i ∉ s := fun he => hi (mem_insert_of_mem he)
    have hn : i ≠ j := fun he => hi (mem_insert.mpr (.inl he))
    have hu : j ∉ insert i s := by simpa [hn.symm] using hj
    have hv (x) (hx : x ∈ s) : rank x < rank j :=
      lt_of_le_of_ne (hl x hx) fun he => hj
        ((hr (mem_insert_of_mem (mem_insert_of_mem hx))
          (mem_insert_of_mem (mem_insert_self _ _)) he) ▸ hx)
    rcases lt_or_ge (rank j) (rank i) with hji | hij
    · refine step hi fun x hx => ?_
      rcases mem_insert.mp hx with rfl | hx
      · exact hji
      exact (hl x hx).trans_lt hji
    have hil : rank i < rank j := lt_of_le_of_ne hij fun he =>
      hn (hr (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) he)
    have hjl : ∀ x ∈ insert i s, rank x < rank j := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hil
      exact hv x hx
    have hm : G.Small a w (insert j (insert i s)) := by rwa [insert_comm]
    have hp : insert i s ⊆ insert i (insert j s) := insert_subset_insert i (subset_insert _ _)
    have hs := ih ht (hr.mono (show (↑(insert i s) : Set I) ⊆ ↑(insert i (insert j s)) from hp))
      (h.restrict hp)
    rw [step hj hv,← add_assoc,exchange hj hi h,insert_comm i j s,step hu hjl,hs,
      ← add_assoc,exchange ht hu hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer
