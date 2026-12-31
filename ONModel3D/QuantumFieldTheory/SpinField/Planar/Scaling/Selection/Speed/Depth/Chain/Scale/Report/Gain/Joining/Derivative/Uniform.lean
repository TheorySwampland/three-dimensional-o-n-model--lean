module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Box

/-! The constants are fixed before the incoming laws and the stationary target. Only the genuine incoming trial needs to identify its logarithmic gradient. -/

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

open Joining.Transport (Near rate rate_pos rate_root level_pos column column_bound
  truncation_bound truncation_scale)
open Tier (lo Slim)

variable {b W H L : ℝ}

theorem uniform (hb : 1 < b) (hκ : 0 < κ) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hH : 0 < H) (hL : 0 < L) (hD : 0 ≤ D)
    (hdD : 60*log b ≤ d*D) (hDW : 2*D+4 ≤ W) (hcW : 24*log b ≤ c*W) :
    ∃ K > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {p q : Letters A} (hp : Trace.Strict p) (hq : Trace.Strict q)
      (hh : Homogeneous p) (hh' : Homogeneous q) {k M j : ℕ} {V : Hilbert p} {X : Hilbert q},
      2 ≤ k → 64 ≤ M → Lower p κ → Lower q κ →
      Passage.Annular p c C → Passage.Annular q c C →
      Slim hp (2*k) d (H*(b^3)^j) V → (Hilbert.sample p hp).law V = 0 →
      Identifies p (Carrier.gradient hh (canon hp V) 0) → Identifies q X →
      (∀ n ≤ Joining.Transport.radius W j, Near (table p hp (box n)) (table q hq (box n)) (L*rate b M j)) →
      ‖Carrier.gradient hh' (canon hq ((Hilbert.tests q).expand (box (Joining.Transport.radius D j))
        (column q hp (Joining.Transport.radius D j) (Joining.Transport.level b j) V))) 0 - X‖ ≤ K * rate b 2 j := by
  have hW : 0 ≤ W := by linarith only [hD,hDW]
  have hlog := Real.log_pos hb
  have hgain : 15*log b ≤ d*D := by linarith only [hdD,hlog]
  have h0 := zero_lt_one.trans hb
  have he : 0 < 1-exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  let U := H*(1-exp (-d))⁻¹ + 2*H^2 + L
  have hU : 0 < U := by unfold U; positivity
  obtain ⟨T,hT,ht⟩ := transfer hd
  obtain ⟨K,hK,hcost⟩ := cost_rate hb hd hc hD hdD hW hcW hT hH hU (add_pos zero_lt_one hL) κ C
  refine ⟨K,hK,?_⟩
  intro A _ _ _ _ p q hp hq hh hh' k M j V X hk hM hl hl' ha ha' hs hz hi hi' hnear
  obtain ⟨hr,hR⟩ := room hD hDW j
  have hY := level_pos h0 j
  have hδ := mul_pos hL (rate_pos h0 M j)
  have hε := mul_pos (add_pos zero_lt_one hL) (rate_pos h0 32 j)
  have htv : Near (table p hp (box (Joining.Transport.radius W j)))
      (table q hq (box (Joining.Transport.radius W j))) (((1+L)*rate b 32 j)^2) :=
    Near.mono (hnear _ le_rfl)
      (rate_root hb.le hL.le (by decide : 0 < 2) (by omega : 32*2 ≤ M) j)
  have hv := truncation_bound hk hd hY hδ.le (hnear (Joining.Transport.radius D j) (by omega)) hs hz
  have hu := hv.mono (truncation_scale hb.le hd hD hgain hH.le hL.le (by omega : 32 ≤ M) j)
  exact (ht (hp := hp) (hq := hq) hh hh' hκ hl hl' hC ha ha' hk (by positivity) hs hi hi' hr hR hε.le htv
    (by positivity : 0 ≤ 2*Joining.Transport.level b j) (column_bound q hp (Joining.Transport.radius D j) hY.le V) hu).trans (hcost j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
