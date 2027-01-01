module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Stream

/-! The past of a denominator is insensitive to future data.
The estimate below is in operator norm on the entire Laurent line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

theorem system_delay (hs : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T)
    (F : V →L[ℝ] E) (C : V →L[ℝ] V) (r : E →L[ℝ] V) (n : ℕ) (w : Line V) :
    system T F C r (delay n w) = delay n (system T F C r w) := by
  rw [system,_root_.sub_apply,_root_.sub_apply,map_sub (delay n),move_delay,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,move_delay,
    delay_sum hs,move_delay]

theorem system_past (ht : Causal T A)
    (F : V →L[ℝ] E) (C : V →L[ℝ] V) (r : E →L[ℝ] V)
    (w : Line V) {n : ℤ} (hn : n ≤ 0) :
    system T F C r (past w) n = system T F C r w n := by
  have hz (j : ℤ) (hj : j < 0) :
      (Line.move 0 F (past w) - Line.move 0 F w) j = 0 := by
    rw [_root_.sub_apply,Line.move_apply,Line.move_apply,sub_zero,past_apply w hj.le,sub_self]
  have he := ht.finite _ hz n
  rw [history_nonpos _ _ hn,map_sub] at he
  have he' : T (Line.move 0 F (past w)) n = T (Line.move 0 F w) n := sub_eq_zero.mp he
  change C (past w (n-0)) - r (T (Line.move 0 F (past w)) (n-0)) =
    C (w (n-0)) - r (T (Line.move 0 F w) (n-0))
  rw [sub_zero,past_apply w hn,he']

theorem system_error (ht : Causal T A)
    (F : V →L[ℝ] E) (C₀ C : V →L[ℝ] V) (r₀ r : E →L[ℝ] V)
    (w : Line V) (hz : ∀ n ≤ (0:ℤ), system T F C r w n = 0) :
    ‖past (system T F C₀ r₀ w)‖ ≤ ‖system T F C₀ r₀ - system T F C r‖ * ‖past w‖ := by
  apply past_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro n hn
  have h := ((system T F C₀ r₀ - system T F C r) (past w)).norm_coe_le_norm n
  have he := h.trans ((system T F C₀ r₀ - system T F C r).le_opNorm (past w))
  rwa [_root_.sub_apply,_root_.sub_apply,system_past ht F C₀ r₀ w hn,
    system_past ht F C r w hn,hz n hn,sub_zero] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
