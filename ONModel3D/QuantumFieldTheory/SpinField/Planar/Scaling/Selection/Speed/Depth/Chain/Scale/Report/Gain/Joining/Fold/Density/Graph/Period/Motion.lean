module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Bound one forward change of base by the preceding error and the actual one-step remainders. No inverse derivative is needed on this side of the window. -/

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

def error (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (d : ℕ → X) (m s i : ℕ) (y : X) :=
  point R m s i (d s + y) - (d (s+i) + point R m (s+1) i y)

theorem start (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (d : ℕ → X)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (y : X) :
    error R d m s 0 y = 0 := by
  simp only [error,point,Nat.cast_zero,Ordinary.argument,ite_true,
    Move.id_jet _ hm,Nat.add_zero,sub_self]

omit [NormedSpace ℝ X] in
theorem growth {u u' z e : X} (he : u+z = u'+e)
    (hz : ‖z‖ ≤ 1/2 * ‖u‖) : ‖u'‖ ≤ 2*‖u‖ + 2*‖e‖ := by
  have h : ‖u'‖ ≤ ‖u+z‖ + ‖e‖ := by
    simpa only [he,add_sub_cancel_right] using norm_sub_le (u+z) e
  linarith only [h,hz,norm_add_le u z,norm_nonneg e,norm_nonneg u]

variable (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Forward l w J R v)
    (hd : d =O[l] w) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0))
    (htr : Translates l w d v (fun t => v (t+1)))

include hw hJ hu hn hnext hR h₀ hf hd hv hbase ht htr
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem step (h : Span f l w b s (fun u => i u+1))
    (hy : y =O[f] (w ∘ s)) (N : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ u in f,
      ‖error R d m (s u) (i u+1) (y u)‖ ≤
        2 * ‖error R d m (s u) (i u) (y u)‖ + w (s u)^N := by
  let j := fun u => s u+i u
  let j' := fun u => j u+1
  let s' := fun u => s u+1
  let z := fun u => d (s u)+y u
  let x := fun m u => point R m (s u) (i u) (z u)
  let y' := fun m u => point R m (s' u) (i u) (y u)
  let a := w ∘ s
  have hi : Span f l w b s i := ⟨h.visit,h.bound.mono fun _ h => Nat.le_of_succ_le h⟩
  have ha := h.scale hw
  have hs := h.visit
  have hs' : Tendsto s' f l := (Contact.shifted hw hJ le_rfl).comp hs
  have hj : Tendsto j f l := later hi hw hJ
  have hj' : Tendsto j' f l := (Contact.shifted hw hJ le_rfl).comp hj
  have he : ∀ᶠ u in f, s' u+i u = j' u :=
    Eventually.of_forall fun _ => by unfold s' j' j; omega
  have hz : z =O[f] a := (hd.comp_tendsto hs).add hy
  have hx (m) : x m =O[f] room a := point_image hi hw hR hs h₀ hz m
  have hy' (m) : y' m =O[f] room a := point_image hi hw hR hs' h₀ hy m
  have hp : BoundedCoeff l (fun t => v (t+1)) :=
    bounded_reindex hv (Contact.shifted hw hJ le_rfl)
  filter_upwards [evaluate hi hw hJ hu hn hd hv hp htr (Eventually.of_forall hy') (N+1),
    eventually_ge_atTop (2*(N+1))] with m hm hM
  let z' := fun u => d (j u)+y' m u
  have hz' : z' =O[f] room a := (offset hi hw hJ hu hn hd).add (hy' m)
  have h₁ := edge hi hw hR hs h₀ hz (h.interior hw hJ) hj EventuallyEq.rfl hv hf hM
  have h₂ := edge hi hw hR hs' h₀ hy (Recenter.active h hw hJ hnext) hj' he hv hf hM
  have h₃ : 1 ≤ m := by omega
  have h₄ := Recenter.jet_small ha (bounded_reindex hv hj) (ht.comp hj) (hx m) hz' h₃
  filter_upwards [Recenter.lower_power ha ((h₁.sub h₂).add hm),
    h₄.bound (half_pos one_pos)] with u hlow hflat
  refine (growth (e := _) ?_ hflat).trans (add_le_add le_rfl hlow)
  have hb := renewal_jet (v ∘ j) h₃ (x m) u
  have hb' := renewal_jet (v ∘ j') h₃ (y' m) u
  rw [Function.comp_apply,hbase] at hb hb'
  change (x m u - (d (j u) + y' m u)) +
      (jet (v ∘ j) m (x m) u - jet (v ∘ j) m z' u) =
    (point R m (s u) (i u+1) (z u) - (d (j' u) + point R m (s' u) (i u+1) (y u))) +
      ((jet (renewal (v ∘ j)) m (x m) u - point R m (s u) (i u+1) (z u) -
        (jet (renewal (v ∘ j')) m (y' m) u - point R m (s' u) (i u+1) (y u))) +
      (jet (v ∘ j') m (y' m) u - jet (v ∘ j) m z' u))
  rw [eq_sub_of_add_eq' hb,eq_sub_of_add_eq' hb']
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
