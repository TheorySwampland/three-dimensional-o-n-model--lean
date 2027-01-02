module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compute each backward argument and its finite composition on either visit. The testing radius and the source order are common to both visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s i : σ → ℕ}
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable [NormedSpace ℝ X] {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y} {d : ℕ → X}
    {y : σ → X} {t : σ → ℕ}

def row (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (s i : σ → ℕ) : Family σ X X :=
  fun u => Ordinary.argument R (s u) (-(i u:ℤ))

theorem row_zero (h₀ : ∀ t, R t 0 = 0) (t i : σ → ℕ) :
    ∀ u, row R t i u 0 = 0 := fun u => Ordinary.argument_zero h₀ (t u) (-(i u:ℤ))

variable (h : Span f l w b s i) (hw : PositiveScale l w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (ht : Tendsto t f l)
include h hw hR ht

theorem Span.control : Controlled f (radius (w ∘ s)) (row R t i) := by
  have hr : Meet.Trajectory.Growth f (fun u => Ordinary.argument R (t u)) := by
    intro n ε hε
    obtain ⟨C,hC,h⟩ := Ordinary.argument_growth hR n ε hε
    exact ⟨C,hC,ht.eventually h⟩
  refine hr.moving (i := fun u => -(i u:ℤ)) (positive (h.scale hw))
    (by positivity : (0:ℝ) ≤ 2*(b+2:ℝ)) ?_
  filter_upwards [h.length hw] with u hu
  rw [Int.natAbs_neg,Int.natAbs_natCast,window_radius]
  linarith only [hu,Nat.cast_nonneg (α := ℝ) b]

variable (h₀ : ∀ t, R t 0 = 0) (hy : y =O[f] (w ∘ s))
include h₀ hy

theorem Span.image (m : ℕ) :
    jet (row R t i) m y =O[f] room (w ∘ s) :=
  (h.control hw hR ht).small (positive (h.scale hw)) (included (h.scale hw) hy) (row_zero h₀ t i) m

theorem Span.compose {Q : Family σ X Y} (hQ : BoundedCoeff f Q)
    (N m : ℕ) (hm : 2*N ≤ m) :
    (fun u => jet Q m (jet (row R t i) m y) u -
      jet (fun u => (Q u).comp (row R t i u)) m y u) =O[f] fun u => w (s u) ^ N := by
  have ha := h.scale hw
  have hb := positive ha
  have hc : Controlled f (radius (w ∘ s)) Q := fun n => slow_of_bound hb (hQ n)
  exact ((h.control hw hR ht).compose hc hb (included ha hy) (row_zero h₀ t i) m).trans
    (pay_radius ha N m hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
