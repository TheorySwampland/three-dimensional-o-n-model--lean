module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Renewal

/-! Subtract a delayed response to make the input causal. The delayed
source first appears strictly after the chosen horizon, so the
correction to the last output is read at index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow.Slot

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {D C : V →L[ℝ] V} {r : E →L[ℝ] V}
    {Z : Line V →L[ℝ] Line V}
    (hs : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T)
    (hD : ∀ b, D (C b) = b)
    (hZ : Z = Line.move 0 C - (Line.move 0 r).comp (T.comp (Line.move 0 F)))

include hs

theorem whole_delay (x y : E) (w v : Line V) (n : ℕ) :
    whole T F x (w - delay n v) n = whole T F x w n + (y - whole T F y v 0) := by
  change (1 + T) (Line.atom x) n + T (Line.move 0 F (w - delay n v)) n =
    ((1 + T) (Line.atom x) n + T (Line.move 0 F w) n) + (y - (Line.atom y 0 + T (Line.atom y) 0 +
      T (Line.move 0 F v) 0))
  rw [(Causal.of_sum hs).before y le_rfl,Line.atom_apply,ite_eq_left rfl,add_zero,
    map_sub (Line.move 0 F),move_delay,map_sub T,delay_sum hs,_root_.sub_apply,
    delay_apply,sub_self]
  abel

include hD hZ

theorem matching (x y : E) (w v : Line V) (n : ℕ)
    (hw : Z w = Line.move 0 r (T (Line.atom x)))
    (hv : Z v = Line.move 0 r (T (Line.atom y)))
    (hz : ∀ j ≤ (0:ℤ), (w - delay n v) j = 0) :
    renewal A F D r n x = whole T F x w n + (y - whole T F y v 0) := by
  have ht := Causal.of_sum hs
  rw [← whole_delay hs]
  refine renewal_eq F D r ht x _ hz n ?_
  intro j hj hj'
  have hd : Z (delay n v) = delay n (Z v) := by
    rw [hZ,_root_.sub_apply,_root_.sub_apply,map_sub (delay n),move_delay,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,move_delay,
      delay_sum hs,move_delay]
    rfl
  have he : Z (w-delay n v) j = r (T (Line.atom x) j) := by
    rw [map_sub Z,hd,hw,hv,_root_.sub_apply,delay_apply,Line.move_apply,
      Line.move_apply,sub_zero,sub_zero,ht.before y (by omega),map_zero,sub_zero]
  let z := w-delay n v
  rw [hZ,_root_.sub_apply,_root_.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Line.move_apply,Line.move_apply,sub_zero] at he
  have hu : C (z j) = r (whole T F x z j) := by
    change C (z j) = r (Line.atom x j + T (Line.atom x) j + T (Line.move 0 F z) j)
    rw [Line.atom_apply,ite_eq_right (by omega),zero_add,map_add]
    exact eq_add_of_sub_eq he
  exact (hD _).symm.trans (congrArg D hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
