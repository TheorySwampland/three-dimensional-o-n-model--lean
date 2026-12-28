module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed chord and two signed radii. The ratio of the active
radius to the chord scale is the varying parameter. The two choices
of sign describe respectively the inner and outer tangencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Chart

open Filter Set Real
open scoped Topology

inductive End where
  | inner
  | outer
  deriving DecidableEq

def pole (p : ℝ) := 99/100 + (101/100)*p^2

def left (p : ℝ) : End → ℝ
  | .inner => pole p + 1/40000
  | .outer => 1/5

def right (p : ℝ) : End → ℝ
  | .inner => pole p + 3/50000
  | .outer => 3/8

def range (p : ℝ) (j : End) := Icc (left p j) (right p j)

def other (p t : ℝ) := (1+p^2) * (101/100 + (1/10000)/(pole p-t))

def ratio (p : ℝ) : End → ℝ → ℝ
  | .inner, t => -(other p t / t)
  | .outer, t => other p t / t - 2

def angle (p t : ℝ) := 2 * arctan (p * ((1/100)/(pole p + 1/100 - t)))

structure Small (p : ℝ) : Prop where
  pos : 0 < p
  bound : p ≤ 1/1000

variable {p t u : ℝ} {j : End}

theorem ordered (p : ℝ) (j : End) : left p j < right p j := by
  cases j <;> simp only [left,right] <;> linarith

theorem Small.square (hp : Small p) : p^2 ≤ 1/1000000 := by
  linarith only [pow_le_pow_left₀ hp.pos.le hp.bound 2]

theorem Small.pole_mem (hp : Small p) : pole p ∈ Icc (99/100:ℝ) (99001/100000) := by
  unfold pole
  constructor <;> linarith only [hp.square,sq_nonneg p]

theorem inner_mem (ht : t ∈ range p .inner) :
    pole p+1/40000 ≤ t ∧ t ≤ pole p+3/50000 := ht

theorem outer_mem (ht : t ∈ range p .outer) : 1/5 ≤ t ∧ t ≤ 3/8 := ht

theorem Small.radius (hp : Small p) (ht : t ∈ range p j) : t ∈ Icc (1/5:ℝ) (991/1000) := by
  cases j with
  | inner =>
    constructor <;> linarith only [hp.pole_mem.1,hp.pole_mem.2,(inner_mem ht).1,(inner_mem ht).2]
  | outer => exact ⟨ht.1,(outer_mem ht).2.trans (by norm_num)⟩

theorem Small.positive (hp : Small p) (ht : t ∈ range p j) : 0 < t :=
  lt_of_lt_of_le (by norm_num) (hp.radius ht).1

theorem Small.away (hp : Small p) (ht : t ∈ range p j) : pole p - t ≠ 0 := by
  cases j with
  | inner => exact ne_of_lt (by linarith only [(inner_mem ht).1])
  | outer => exact ne_of_gt (by linarith only [hp.pole_mem.1,(outer_mem ht).2])

theorem Small.other_mono (hp : Small p) (j : End) : StrictMonoOn (other p) (range p j) := by
  intro t ht u hu htu
  have hd : 0 < (pole p - t) * (pole p - u) := by
    cases j with
    | inner =>
      exact mul_pos_of_neg_of_neg (by linarith only [(inner_mem ht).1])
        (by linarith only [(inner_mem hu).1])
    | outer =>
      exact mul_pos (by linarith only [hp.pole_mem.1,(outer_mem ht).2])
        (by linarith only [hp.pole_mem.1,(outer_mem hu).2])
  unfold other
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [add_lt_add_iff_left,← sub_pos,div_sub_div _ _ (hp.away hu) (hp.away ht)]
  exact div_pos (by linarith only [htu]) (by rwa [mul_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip.Chart
end
