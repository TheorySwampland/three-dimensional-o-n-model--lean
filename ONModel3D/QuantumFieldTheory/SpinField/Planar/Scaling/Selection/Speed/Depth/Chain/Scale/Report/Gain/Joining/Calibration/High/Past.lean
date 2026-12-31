module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Causal

/-! The nonpositive part of a compensated ladder table depends only
on the input through index zero. Keep the zero coefficient throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot
open BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E]

def past (x : Line E) : Line E :=
  ofNormedAddCommGroupDiscrete (fun i : ℤ => if i ≤ 0 then x i else 0) ‖x‖
    fun i => by split; exact x.norm_coe_le_norm _; simp

theorem past_apply (x : Line E) {n : ℤ} (hn : n ≤ 0) : past x n = x n := ite_eq_left hn

theorem le_past (x : Line E) {n : ℤ} (hn : n ≤ 0) : ‖x n‖ ≤ ‖past x‖ :=
  (congrArg norm (past_apply x hn).symm).trans_le ((past x).norm_coe_le_norm n)

theorem past_le {C : ℝ} (x : Line E) (hc : 0 ≤ C) (h : ∀ n ≤ (0:ℤ), ‖x n‖ ≤ C) :
    ‖past x‖ ≤ C := by
  refine (BoundedContinuousFunction.norm_le hc).mpr fun n => ?_
  change ‖if n ≤ 0 then x n else 0‖ ≤ C
  split
  · exact h _ ‹_›
  simpa only [norm_zero] using hc

theorem past_zero (x : Line E) (hx : ‖past x‖ ≤ 0) (n : ℤ) (hn : n ≤ 0) : x n = 0 :=
  norm_le_zero_iff.mp ((le_past x hn).trans hx)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (F : Frame κ) {γ : ℝ}

local notation "V" => (κ → ℝ)

theorem denominator_past (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) (v : ListTable κ)
    (x : Line V) (n : ℤ) (hn : n ≤ 0) :
    denominator F γ v (past x) n = denominator F γ v x n := by
  have hs := (ContinuousLinearMap.apply ℝ (Transfer κ) v).hasSum (term_summable F hγ hl).hasSum
  have hc : Causal ((∑' j, term F γ j) v)
      (fun j => discount F γ j • atLevel (j+1) v) := by
    refine Causal.of_sum (hs.congr_fun fun j => ?_)
    change Line.move ((j:ℤ)+1) (discount F γ j • _) = term F γ j _
    rw [map_smul]
    rfl
  have hz (j : ℤ) (hj : j < 0) : (past x - x) j = 0 := by
    change past x j - x j = 0
    rw [past_apply x hj.le,sub_self]
  have he := hc.finite _ hz n
  rw [history_nonpos _ _ hn,map_sub] at he
  have he' : ((∑' j, term F γ j) v) (past x) n = ((∑' j, term F γ j) v) x n :=
    sub_eq_zero.mp he
  change atLevel 0 v (past x (n-0)) - ((∑' j, term F γ j) v) (past x) n =
    atLevel 0 v (x (n-0)) - ((∑' j, term F γ j) v) x n
  rw [sub_zero,past_apply x hn,he']

theorem error (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) (v w : ListTable κ) (x : Line V)
    (hz : ∀ n ≤ (0:ℤ), denominator F γ w x n = 0) :
    ‖past (denominator F γ v x)‖ ≤ ‖denominator F γ v - denominator F γ w‖ * ‖past x‖ := by
  refine past_le _ (by positivity) fun n hn => ?_
  let L := denominator F γ v - denominator F γ w
  have he : L (past x) n = denominator F γ v x n := by
    change denominator F γ v (past x) n - denominator F γ w (past x) n = _
    rw [denominator_past F hγ hl v x n hn,denominator_past F hγ hl w x n hn,hz n hn,sub_zero]
  rw [← he]
  exact ((L (past x)).norm_coe_le_norm n).trans (L.le_opNorm _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
