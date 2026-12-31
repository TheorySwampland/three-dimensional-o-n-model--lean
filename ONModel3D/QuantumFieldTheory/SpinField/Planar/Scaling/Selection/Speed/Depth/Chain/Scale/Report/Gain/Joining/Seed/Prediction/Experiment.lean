module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Joint readings on one weighted experiment. The conditioning boxes
are nested, although the underlying readings can change at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory Reference
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (clip_test)
open Real (exp)
open scoped Classical

variable {A Ω : Type} [Fintype A] [MeasurableSpace Ω] {k r : ℕ} {d D : ℝ}

def read (Y : Ω → Site → A) (v : Site) (r : ℕ) (ω : Ω) : Word A r :=
  (box r).restrict (Reference.shift v (Y ω))

structure Experiment (A Ω : Type) [Fintype A] [MeasurableSpace Ω] where
  μ : ProbabilityMeasure Ω
  report : Ω → Site → A
  law : Table A
  shown : ∀ v r, Display μ.toMeasure (read report v r) (law v r)
  energy : Site → ℕ → Ω → ℝ
  zero : ∀ v ω, energy v 0 ω = 0
  bounded : ∀ v r, ∃ C, Test (energy v r) C

namespace Experiment

variable (e : Experiment A Ω) (v : Site)

def value (d : ℝ) (r : ℕ) (ω : Ω) := clip (exp (d*r)) (e.energy v r ω)

def prediction (d : ℝ) : LocalArray A := fun v r x =>
  ∫ ω, e.value v d r ω ∂slice e.μ.toMeasure (read e.report v r) id x

theorem test (d : ℝ) (r : ℕ) : Test (e.value v d r) (exp (d*r)) :=
  clip_test (Real.exp_pos _).le (e.bounded v r).choose_spec.1

theorem base (d : ℝ) (x : Word A 0) : e.prediction d v 0 x = 0 := by
  simp [prediction,value,e.zero,clip]

theorem previous (d : ℝ) (x : Word A (r+1)) :
    e.prediction d v r (drop x) =
      ∫ ω, e.value v d r ω ∂slice e.μ.toMeasure (read e.report v (r+1)) drop (drop x) := rfl

theorem increment_bound (hd : 0 < d) (x : Word A r) (hx : 0 < e.law v r x) :
    |increments (e.prediction d) v r x| ≤ 2*exp (d*r) := by
  cases r with
  | zero =>
    rw [increments,e.base,abs_zero]
    positivity
  | succ r =>
    have h := e.shown v (r+1)
    have : IsProbabilityMeasure (slice e.μ.toMeasure (read e.report v (r+1)) id x) := prob h id hx
    have : IsProbabilityMeasure (slice e.μ.toMeasure (read e.report v (r+1)) drop (drop x)) :=
      prob h drop hx
    simp only [increments,e.previous,two_mul]
    refine (abs_sub _ _).trans (add_le_add ((e.test v d (r+1)).mean
      (slice e.μ.toMeasure (read e.report v (r+1)) id x)) (((e.test v d r).mean (slice e.μ.toMeasure (read e.report v (r+1)) drop (drop x))).trans ?_))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) hd.le)

structure Step (e : Experiment A Ω) (v : Site) (k : ℕ) (r : ℕ) (H E B : ℝ) : Prop where
  before : (∫ ω, |e.energy v r ω|^(k+1) ∂e.μ.toMeasure) ≤ H
  after : (∫ ω, |e.energy v (r+1) ω|^(k+1) ∂e.μ.toMeasure) ≤ H
  change : (∫ ω, |e.energy v (r+1) ω - e.energy v r ω| ∂e.μ.toMeasure) ≤ E
  screen : Barrier e.μ.toMeasure (read e.report v (r+1)) (e.law v (r+1)) drop (e.energy v r) B

variable {e : Experiment A Ω} {v : Site} {H E B : ℝ}

theorem Step.price (s : e.Step v k r H E B) (hd : 0 < d) (hH : 0 ≤ H) :
    ∑ x, e.law v (r+1) x * |increments (e.prediction d) v (r+1) x| ≤
      E + 2*(H/exp (d*r)^k) + 2*exp (d*r)*B := by
  obtain ⟨_,hf⟩ := e.bounded v r
  obtain ⟨_,hg⟩ := e.bounded v (r+1)
  have hm : exp (d*r) ≤ exp (d*(r+1:ℕ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) hd.le)
  have ha : Reads (e.energy v r) (e.value v d r) := fun _ _ he => congrArg (clip _) he
  exact (change_bound (e.shown v (r+1)) s.screen (Real.exp_pos _) (e.test v d r) ha
    (e.test v d (r+1))).trans (add_le_add (clipped_distance (Real.exp_pos _) hm hf hg
      s.before s.after s.change hH) le_rfl)

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
