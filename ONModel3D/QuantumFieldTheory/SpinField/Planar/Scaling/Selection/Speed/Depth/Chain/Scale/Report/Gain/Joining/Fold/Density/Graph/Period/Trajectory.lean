module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Control the forward coordinate polynomial before composing with a measured table or a local drift. Both probes use one truncation order and the original speed ball. -/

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

def row (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (t i : σ → ℕ) : Family σ X X :=
  fun u => Ordinary.argument R (t u) (i u:ℤ)

def point (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (m t i : ℕ) (x : X) :=
  (Ordinary.argument R t (i:ℤ)).partialSum (m+1) x

theorem row_zero (h₀ : ∀ t, R t 0 = 0) (t i : σ → ℕ) :
    ∀ u, row R t i u 0 = 0 := fun _ => Ordinary.argument_zero h₀ _ _

variable (h : Span f l w b s i) (hw : PositiveScale l w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (ht : Tendsto t f l)
include h hw hR ht

theorem trajectory : Controlled f (radius (w ∘ s)) (row R t i) := by
  have hr : Meet.Trajectory.Growth f (fun u => Ordinary.argument R (t u)) := by
    intro n ε hε
    obtain ⟨C,hC,h⟩ := Ordinary.argument_growth hR n ε hε
    exact ⟨C,hC,ht.eventually h⟩
  refine hr.moving (i := fun u => (i u:ℤ)) (positive (h.scale hw))
    (by positivity : (0:ℝ) ≤ 2*(b+2:ℝ)) ?_
  filter_upwards [h.length hw] with u hu
  rw [Int.natAbs_natCast,Recenter.window_radius]
  linarith only [hu,Nat.cast_nonneg (α := ℝ) b]

variable (h₀ : ∀ t, R t 0 = 0) (hy : y =O[f] (w ∘ s))
include h₀ hy

theorem point_image (m : ℕ) :
    (fun u => point R m (t u) (i u) (y u)) =O[f] room (w ∘ s) :=
  (trajectory h hw hR ht).small (positive (h.scale hw)) (included (h.scale hw) hy) (row_zero h₀ t i) m

theorem compose {Q : Family σ X Y} (hQ : BoundedCoeff f Q)
    (N m : ℕ) (hm : 2*N ≤ m) :
    (fun u => jet Q m (fun u => point R m (t u) (i u) (y u)) u -
      jet (fun u => (Q u).comp (row R t i u)) m y u) =O[f] fun u => w (s u) ^ N := by
  have ha := h.scale hw
  have hb := positive ha
  have hc : Controlled f (radius (w ∘ s)) Q := fun n => slow_of_bound hb (hQ n)
  exact ((trajectory h hw hR ht).compose hc hb (included ha hy) (row_zero h₀ t i) m).trans
    (pay_radius ha N m hm)

theorem edge (ht₀ : ∀ᶠ u in f, i u+1 ≤ actual w J (t u))
    {j : σ → ℕ} (hj : Tendsto j f l) (he : ∀ᶠ u in f, t u+i u = j u)
    (hv : BoundedCoeff l v) (hf : Forward l w J R v) {N m : ℕ} (hm : 2*N ≤ m) :
    (fun u => jet (Move.renewal (v ∘ j)) m
      (fun u => point R m (t u) (i u) (y u)) u - point R m (t u) (i u+1) (y u))
      =O[f] fun u => w (s u)^N := by
  refine (compose h hw hR ht h₀ hy (renewal_bound (bounded_reindex hv hj)) N m hm).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually (hf m),ht₀,he] with u hs ht he
  have hh := hs _ ht
  rw [he] at hh
  refine congrArg (fun z => jet (Move.renewal (v ∘ j)) m
    (fun u => point R m (t u) (i u) (y u)) u - z) ?_
  change ((Move.renewal v (j u)).comp (Ordinary.argument R (t u) (i u:ℤ))).partialSum
    (m+1) (y u) = _
  rw [point,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.partialSum]
  exact sum_congr rfl fun k hk => congrArg (fun P => P (fun _ => y u))
    (hh k (Nat.le_of_lt_succ (mem_range.mp hk)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
