module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Argument
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Evaluate

/-! Reindex the full moving-center relation at each lower visit, enlarge the testing scale, then regain any prescribed power of the original speed. -/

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

theorem reindexed (hp : Translates l w d p q) (ht : Tendsto t f l) :
    Translates f (w ∘ t) (d ∘ t) (p ∘ t) (q ∘ t) := by
  intro n N
  filter_upwards [hp n N] with m hm
  have h : Tendsto (fun u : σ × X => (t u.1,u.2)) (f ×ˢ ⊤) (l ×ˢ ⊤) :=
    (ht.comp tendsto_fst).prodMk tendsto_top
  exact hm.comp_tendsto h

variable (h : Span f l w b s i) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) (hu : Depth.Uniform l w 4)
    (hn : ∀ n, 0 ≤ w n) (hd : d =O[l] w)
include h hw hJ hu hn hd

omit [NormedSpace ℝ X] in
theorem Span.displacement :
    (fun u => d (s u - i u)) =O[f] room (w ∘ s) :=
  (hd.comp_tendsto (h.earlier hw hJ)).trans (h.speed hw hJ hu hn)

theorem Span.evaluate (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (he : Translates l w d p q)
    {Y₀ : ℕ → σ → X} (hy : ∀ᶠ m in atTop, Y₀ m =O[f] room (w ∘ s)) (N : ℕ) :
    ∀ᶠ m in atTop, (fun u =>
      jet (fun u => q (s u - i u)) m (Y₀ m) u -
      jet (fun u => p (s u - i u)) m (fun z => d (s z - i z) + Y₀ m z) u)
      =O[f] fun u => w (s u)^N := by
  have ht := h.earlier hw hJ
  have ha := h.scale hw
  have h₀ := (room_positive ha).zero
  have hx := (h.displacement hw hJ hu hn hd).trans_tendsto h₀
  have hr := (reindexed he ht).of_scale (h.speed hw hJ hu hn)
  have hv := hr.evaluate (bounded_reindex hp ht) (bounded_reindex hq ht) h₀ hx
    (t := id) (y := Y₀) tendsto_id hy (4*N)
  exact hv.mono fun _ hm => hm.trans (pay_room ha N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
