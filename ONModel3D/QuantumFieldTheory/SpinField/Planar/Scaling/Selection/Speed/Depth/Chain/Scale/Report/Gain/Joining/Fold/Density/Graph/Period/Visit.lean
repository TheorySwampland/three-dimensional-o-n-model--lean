module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Evaluate
import Mathlib.Tactic.Positivity

/-! Recenter on the later visit selected by a varying nonnegative period. Use the original speed to control all positive shifts in a logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Finset Meet Meet.Green Selection.Path Selection.Path.Series
open Move Lag
open Lag.Recenter (Span room radius positive included inside pay_radius pay_room)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {l : Filter ℕ} {w J : ℕ → ℝ}
    {b : ℕ} {s t i : σ → ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X} {y : σ → X}

variable (h : Span f l w b s i) (hw : PositiveScale l w) (hJ : Depth.Common l w J)
include h hw hJ

theorem later : Tendsto (fun u => s u+i u) f l := by
  intro Q hQ
  change ∀ᶠ u in f, s u+i u ∈ Q
  have ht := hJ.contains hw (show ∀ᶠ n in l, n ∈ Q from hQ) 1
  filter_upwards [h.interior hw hJ,h.visit.eventually ht] with u hi hu
  rw [one_mul] at hu
  exact Depth.inside ((show Nat.dist (s u) (s u+i u) ≤ actual w J (s u) by
    unfold Nat.dist; omega).trans_lt (Nat.cast_lt.mp hu))

variable (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
include hu hn

theorem speed : (fun u => w (s u+i u)) =O[f] room (w ∘ s) := by
  have hh : Input f (w ∘ s) (fun u => w (s u+i u)) := by
    refine input_of_envelope (h.scale hw) (by positivity : (0:ℝ) ≤ b+2) ?_
    intro δ hδ
    refine IsBigO.of_bound 4 ?_
    filter_upwards [h.interior hw hJ,h.length hw,h.visit.eventually
      (hJ.growth hw hu (by norm_num) hn hδ 1)] with u hi he hg
    have h₀ : Nat.dist (s u) (s u+i u) ≤ i u := by unfold Nat.dist; omega
    have ht := (hg (s u+i u) (by rw [one_mul]; exact Nat.cast_le.mpr (h₀.trans hi))).1
    rw [Real.norm_of_nonneg (hn _),Function.comp_apply,Real.norm_of_nonneg
      (mul_nonneg (hn _) (Real.exp_pos _).le),← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h₀).trans he) hδ.le))
      (mul_nonneg (by norm_num) (hn _)))
  exact hh.small.trans (Recenter.inside (h.scale hw))

variable (hd : d =O[l] w)
include hd

omit [NormedSpace ℝ X] in
theorem offset : (fun u => d (s u+i u)) =O[f] room (w ∘ s) :=
  (hd.comp_tendsto (later h hw hJ)).trans (speed h hw hJ hu hn)

theorem evaluate (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (he : Translates l w d p q)
    {Y₀ : ℕ → σ → X} (hy : ∀ᶠ m in atTop, Y₀ m =O[f] room (w ∘ s)) (N : ℕ) :
    ∀ᶠ m in atTop, (fun u =>
      jet (fun u => q (s u+i u)) m (Y₀ m) u -
      jet (fun u => p (s u+i u)) m (fun z => d (s z+i z) + Y₀ m z) u)
      =O[f] fun u => w (s u)^N := by
  have ht := later h hw hJ
  have ha := h.scale hw
  have h₀ := (Recenter.room_positive ha).zero
  have hx := (offset h hw hJ hu hn hd).trans_tendsto h₀
  have hr := (Recenter.reindexed he ht).of_scale (speed h hw hJ hu hn)
  have hv := hr.evaluate (bounded_reindex hp ht) (bounded_reindex hq ht) h₀ hx
    (t := id) (y := Y₀) tendsto_id hy (4*N)
  exact hv.mono fun _ hm => hm.trans (pay_room ha N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
