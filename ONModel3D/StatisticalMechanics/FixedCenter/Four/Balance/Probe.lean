module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Tail
import Mathlib.Tactic

/-! The measurable extension of the moderate-count fields uses the clipped
coefficients of the snapshot test, with the opposite sign in reverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (a : E → ℝ) {b K R s : ℝ} {n : ℕ}

def probe (b s : ℝ) (rev : Bool) (z : Snapshot N V E) (d : Index E) :=
  if d.1.2 then Flow.part (G.Z z.1 s z.2 (d.1.1,true)) d.2 *
    Difference.coefficient G a b s (!rev) (View.record G s z) d.1.1 else 0

def test (b c : ℝ) (rev : Bool) (j : Fin (2*n)) (q : Base N V E) (x : Flow.Space E) :=
  if j ∈ Ito.later n then c • probe G a b (Ito.time b n (node rev j)) rev (q,x) else 0

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem continuous_part (s : ℝ) (i : Side E) (l : Fin 2) :
    Continuous (fun z : Snapshot N V E => Flow.part (G.Z z.1 s z.2 (i,true)) l) := by
  simp_rw [Flow.part_Z]
  exact (continuous_const.add (continuous_const.mul
    ((Flow.continuous_part l).comp ((continuous_apply _).comp (G.continuous_drift.comp
      continuous_fst))))).add ((continuous_apply _).comp continuous_snd)

theorem measurable_probe (b : ℝ) (hs : 0 < s) (rev : Bool) :
    Measurable (probe G a b s rev) := by
  refine Measurable.of_eval fun d => ?_
  unfold probe
  split
  · exact (continuous_part G s _ _).measurable.mul ((measurable_pi_apply d.1.1).comp
      ((Difference.measurable_coefficient G a b hs (!rev)).comp (View.continuous_record G s).measurable))
  exact measurable_const

theorem measurable_test (hb : 0 < b) (hn : 0 < n) (c : ℝ) (rev : Bool) (j : Fin (2*n)) :
    Measurable (Function.uncurry (test G a b c rev j)) := by
  change Measurable (fun z : Snapshot N V E => test G a b c rev j z.1 z.2)
  by_cases hj : j ∈ Ito.later n
  · have hs := (half_pos hb).trans_le (node_time hb hn hj rev).1
    simp only [test, ite_eq_left hj]
    exact (measurable_const (a := c)).smul (measurable_probe G a b hs rev)
  simp only [test, ite_eq_right hj]
  exact measurable_const

theorem probe_other (b s : ℝ) (rev : Bool) (z : Snapshot N V E) (i : Side E) (l : Fin 2) :
    probe G a b s rev z ((i,false),l) = 0 := rfl

theorem field_other (s : ℝ) (rev : Bool) (z : Snapshot N V E) (i : Side E) (l : Fin 2) :
    field G a rev s z ((i,false),l) = 0 := by cases rev <;> rfl

theorem probe_eq (w : Difference.Window b K R) (hs : s ∈ Ito.slab b)
    {z : Snapshot N V E} (hz : z ∈ region N V E K R) (rev : Bool) (i : Side E) (l : Fin 2) :
    probe G a b s rev z (Flow.axis i l) =
      if Difference.U G a s z i ≤ b⁻¹ then
        orientation rev * field G a rev s z (Flow.axis i l) else 0 := by
  have ht := w.box G hs hz.1 hz.2
  change Flow.part (G.Z z.1 s z.2 (i,true)) l *
    Difference.coefficient G a b s (!rev) (View.record G s z) i = _
  rw [Difference.coefficient_record G a (w.pos hs) w.hb (w.product hs) hz.1 ht]
  split
  · cases rev <;> simp only [orientation,field,Flow.forward,Flow.backward,Flow.lift,
      Flow.unit,Flow.part_div,Difference.U,Difference.W,Leaf.w,Leaf.z,Bool.not_false,
      Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> ring
  exact mul_zero _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
