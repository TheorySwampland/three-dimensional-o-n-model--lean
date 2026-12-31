module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Column

/-! The same target law serves as the comparison point for both consecutive columns. No stationary potential is used in its construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Joining.Transport (Near rate rate_succ target)
open Tier (lo Slim)

variable {b W H L : ℝ}

private theorem observed {μ : ℕ → Letters A} (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q)
    (b D : ℝ) (j : ℕ) (V : ∀ i, Hilbert (μ i)) (h : Joining.Transport.radius D j ≤ n) :
    lo hq n (target hp q b D V j) = target hp q b D V j :=
  (Hilbert.sample q hq).localize_expand (Critical.Cut.box_subset h) _

theorem adjacent (hb : 1 < b) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hH : 0 < H) (hL : 0 < L) (hD : 0 ≤ D)
    (hdD : 60*log b ≤ d*D) (hDW : 2*D+4 ≤ W) (hcW : 24*log b ≤ c*W) :
    ∃ K > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {μ : ℕ → Letters A} {q : Letters A}
      (hp : ∀ i, Trace.Strict (μ i)) (hq : Trace.Strict q)
      (hh : ∀ i, Homogeneous (μ i)) (hh' : Homogeneous q) {k M : ℕ} (V : ∀ i, Hilbert (μ i)),
      2 ≤ k → 64 ≤ M → (∀ i, Lower (μ i) κ) → Lower q κ →
      (∀ i, Passage.Annular (μ i) c C) → Passage.Annular q c C →
      (∀ i, Slim (hp i) (2*k) d (H*(b^3)^i) (V i)) →
      (∀ i, (Hilbert.sample (μ i) (hp i)).law (V i) = 0) →
      (∀ i, Identifies (μ i) (Carrier.gradient (hh i) (canon (hp i) (V i)) 0)) →
      (∀ i n, n ≤ Joining.Transport.radius W i →
        Near (table (μ i) (hp i) (box n)) (table q hq (box n)) (L*rate b M i)) →
      ∀ j, ‖Carrier.gradient hh'
        (canon hq (target hp q b D V (j+1) - target hp q b D V j)) 0‖ ≤ K * rate b 2 j := by
  obtain ⟨K,hK,hu⟩ := uniform hb hκ hc hC hd hH hL hD hdD hDW hcW
  refine ⟨2*K,by positivity,?_⟩
  intro A _ _ _ _ μ q hp hq hh hh' k M V hk hM hl hl' ha ha' hs hz hi hnear
  obtain ⟨X,hX⟩ := identifies hκ hl' ha' hc
  have hx (j : ℕ) :
      ‖Carrier.gradient hh' (canon hq (target hp q b D V j)) 0 - X‖ ≤ K*rate b 2 j :=
    hu (hp j) hq (hh j) hh' (j := j) (V := V j) hk hM (hl j) hl' (ha j) ha' (hs j) (hz j) (hi j) hX (hnear j)
  intro j
  rw [local_sub hq hh' (observed hp hq b D (j+1) V (le_max_left ..))
    (observed hp hq b D j V (le_max_right ..))]
  have hx' := hx j
  rw [norm_sub_rev] at hx'
  exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans
    ((add_le_add ((hx (j+1)).trans (mul_le_mul_of_nonneg_left (rate_succ hb.le 2 j) hK.le))
      hx').trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
