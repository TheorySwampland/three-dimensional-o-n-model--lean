module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control all selected lower indices by a single time filter. Their speeds cost an arbitrarily small exponential in the distance, uniformly for each fixed number of logarithmic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type*} [NormedAddCommGroup X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s i : σ → ℕ}
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)

structure Span (f : Filter σ) (l : Filter ℕ) (w : ℕ → ℝ) (b : ℕ) (s i : σ → ℕ) : Prop where
  visit : Tendsto s f l
  bound : ∀ᶠ u in f, i u ≤ depth w b (s u) + 1

variable (h : Span f l w b s i) (hw : PositiveScale l w)
include h hw

theorem Span.scale : PositiveScale f (w ∘ s) :=
  ⟨h.visit.eventually hw.pos,hw.zero.comp h.visit⟩

theorem Span.length :
    ∀ᶠ u in f, (i u:ℝ) ≤ (b+2:ℝ) * window (w ∘ s) u := by
  filter_upwards [h.bound,h.visit.eventually (hw.upper_depth b),h.visit.eventually hw.large]
    with u hi hb hh
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ ((b:ℝ)+2) * window w (s u)
  linarith only [hb,hh]

variable (hJ : Depth.Common l w J)
include hJ

theorem Span.interior : ∀ᶠ u in f, i u ≤ actual w J (s u) := by
  have ht := (Contact.room hw hJ.nonneg hJ.room).interior (b+2)
  filter_upwards [h.length hw,h.visit.eventually ht] with u hi hu
  refine le_trans (Nat.cast_le (α := ℝ) |>.mp ?_) hu
  exact hi.trans (by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using! lower_depth w (b+2) (s u))

theorem Span.earlier : Tendsto (fun u => s u - i u) f l := by
  intro Q hQ
  change ∀ᶠ u in f, s u - i u ∈ Q
  have ht := hJ.contains hw (show ∀ᶠ n in l, n ∈ Q from hQ) 1
  filter_upwards [h.interior hw hJ,h.visit.eventually ht] with u hi hu
  rw [one_mul] at hu
  exact Depth.inside ((show Nat.dist (s u) (s u - i u) ≤ actual w J (s u) by
    unfold Nat.dist; omega).trans_lt (Nat.cast_lt.mp hu))

theorem Span.before (hl : l ≤ atTop) : ∀ᶠ u in f, i u ≤ s u := by
  filter_upwards [(h.earlier hw hJ).eventually ((eventually_ge_atTop 1).filter_mono hl)] with u hu
  omega

theorem Span.speed (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n) :
    (fun u => w (s u - i u)) =O[f] room (w ∘ s) := by
  have hh : Input f (w ∘ s) (fun u => w (s u - i u)) := by
    refine input_of_envelope (h.scale hw) (by positivity : (0:ℝ) ≤ b+2) ?_
    intro δ hδ
    refine IsBigO.of_bound 4 ?_
    filter_upwards [h.interior hw hJ,h.length hw,h.visit.eventually
      (hJ.growth hw hu (by norm_num) hn hδ 1)] with u hi he hg
    have h₀ : Nat.dist (s u) (s u - i u) ≤ i u := by unfold Nat.dist; omega
    have ht := (hg (s u - i u) (by rw [one_mul]; exact Nat.cast_le.mpr (h₀.trans hi))).1
    rw [Real.norm_of_nonneg (hn _),Function.comp_apply,Real.norm_of_nonneg
      (mul_nonneg (hn _) (Real.exp_pos _).le),← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h₀).trans he) hδ.le))
      (mul_nonneg (by norm_num) (hn _)))
  exact hh.small.trans (inside (h.scale hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
