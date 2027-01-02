module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Motion
import Mathlib.Tactic.Linarith

/-! Subtract the two real updates at corresponding lower times. Flatness permits inversion of the leading displacement with loss at most two on every active edge. -/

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

omit [NormedSpace ℝ X] in
theorem backward {u u' z e : X} (he : u' + z = u + e)
    (hz : ‖z‖ ≤ 1/2 * ‖u'‖) : ‖u'‖ ≤ 2 * ‖u‖ + 2 * ‖e‖ := by
  have h : ‖u'‖ ≤ ‖u+e‖ + ‖z‖ := by
    simpa only [← he,add_sub_cancel_right] using norm_sub_le (u+e) z
  linarith only [h,hz,norm_add_le u e]

omit [NormedSpace ℝ X] in
theorem lower_power (ha : PositiveScale f a) {N : ℕ} {u : σ → X}
    (h : u =O[f] fun s => a s ^ (N+1)) :
    ∀ᶠ s in f, 2*‖u s‖ ≤ a s ^ N := by
  obtain ⟨C,hC,hC'⟩ := h.exists_pos
  have hz := ha.zero.const_mul (2*C)
  filter_upwards [ha.pos,hC'.bound,hz.eventually_le_const (by simp : (2*C)*0 < 1)]
    with s hs ht hu
  rw [Real.norm_of_nonneg (pow_nonneg hs.le _),pow_succ'] at ht
  exact (mul_le_mul_of_nonneg_left ht two_pos.le).trans (by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hs.le _) hu)

open Selection.Path.Secant (derivative)

variable (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Follows l w J R v)
    (hd : d =O[l] w) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0))
    (htr : Translates l w d v (fun t => v (t+1)))

include hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem step (h : Span f l w b s (fun u => i u+1))
    (hy : y =O[f] (w ∘ s)) (N : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ u in f,
      ‖error R d m (s u) (i u+1) (y u)‖ ≤
        2 * ‖error R d m (s u) (i u) (y u)‖ + w (s u)^N := by
  let j := fun u => s u - (i u + 1)
  let j' := fun u => j u + 1
  let s' := fun u => s u + 1
  let z := fun u => d (s u) + y u
  let x := fun m u => point R m (s u) (i u+1) (z u)
  let y' := fun m u => point R m (s' u) (i u+1) (y u)
  let a := w ∘ s
  have ha := h.scale hw
  have hs := h.visit
  have hs' : Tendsto s' f l := (Contact.shifted hw hJ le_rfl).comp hs
  have hj : Tendsto j f l := h.earlier hw hJ
  have hj' : Tendsto j' f l := (Contact.shifted hw hJ le_rfl).comp hj
  have he : ∀ᶠ u in f, s' u - (i u+1) = j' u := by
    filter_upwards [h.before hw hJ hl] with u hu
    unfold s' j' j
    omega
  have hz : z =O[f] a := (hd.comp_tendsto hs).add hy
  have hx (m) : x m =O[f] room a := h.image hw hR hs h₀ hz m
  have hy' (m) : y' m =O[f] room a := h.image hw hR hs' h₀ hy m
  have hp : BoundedCoeff l (fun t => v (t+1)) :=
    bounded_reindex hv (Contact.shifted hw hJ le_rfl)
  filter_upwards [h.evaluate hw hJ hu hn hd hv hp htr (Eventually.of_forall hy') (N+1),
    eventually_ge_atTop (2*(N+1))] with m hm hM
  let z' := fun u => d (j u) + y' m u
  have hz' : z' =O[f] room a := (h.displacement hw hJ hu hn hd).add (hy' m)
  have h₁ := edge h hw hR hs h₀ hz (h.interior hw hJ) hj EventuallyEq.rfl hv hf hM
  have h₂ := edge h hw hR hs' h₀ hy (active h hw hJ hnext) hj' he hv hf hM
  have h₃ : 1 ≤ m := by omega
  have h₄ := jet_small ha (bounded_reindex hv hj) (ht.comp hj) (hx m) hz' h₃
  filter_upwards [lower_power ha ((h₁.sub h₂).add hm),h₄.bound (half_pos one_pos),h.before hw hJ hl]
    with u hlow hflat hbefore
  refine (backward (e := _) ?_ hflat).trans (add_le_add le_rfl hlow)
  have hb := renewal_jet (v ∘ j) h₃ (x m) u
  have hb' := renewal_jet (v ∘ j') h₃ (y' m) u
  rw [Function.comp_apply,hbase] at hb hb'
  unfold error
  rw [show s u - i u = j' u by unfold j' j; omega]
  change (x m u - (d (j u) + y' m u)) +
      (jet (v ∘ j) m (x m) u - jet (v ∘ j) m z' u) =
    (point R m (s u) (i u) (z u) - (d (j' u) + point R m (s' u) (i u) (y u))) +
      ((jet (renewal (v ∘ j)) m (x m) u - point R m (s u) (i u) (z u) -
        (jet (renewal (v ∘ j')) m (y' m) u - point R m (s' u) (i u) (y u))) +
      (jet (v ∘ j') m (y' m) u - jet (v ∘ j) m z' u))
  rw [eq_sub_of_add_eq' hb,eq_sub_of_add_eq' hb']
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
