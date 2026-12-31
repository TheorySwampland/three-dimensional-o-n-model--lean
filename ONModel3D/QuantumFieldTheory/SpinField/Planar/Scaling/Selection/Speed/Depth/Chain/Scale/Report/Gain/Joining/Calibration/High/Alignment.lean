module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Absorb

/-! Align the negative tails at any prescribed horizon. Matching the
low coordinate after n forward steps suffices. No estimates on inverse
powers in the entire Hilbert space are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow.Slot

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t P : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {L ρ α β : ℝ}

omit [CompleteSpace H] in
theorem Split.trace (s : Split t P α β) (x : Line H) (y : H)
    (he : ∀ j ≤ (0:ℤ), x j = t (x (j-1))) (n : ℕ)
    (h : P (x 0) = (t^n) (P y)) : P (x (0-n)) = P y := by
  induction n generalizing y with
  | zero =>
    rw [Nat.cast_zero,sub_zero]
    rw [pow_zero] at h
    exact h
  | succ n ih =>
    have hh : P (x (0-n)) = P (t y) := ih (t y) (by
      rw [s.commute]
      rw [pow_succ] at h
      exact h)
    rw [he _ (by omega),s.commute,s.commute] at hh
    rw [Nat.cast_succ,← sub_sub]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply norm_le_zero_iff.mp
    refine (s.low _).trans_eq ?_
    rw [map_sub P,map_sub t,hh,sub_self,norm_zero,mul_zero]

variable (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hl : ρ ≤ L)
    (s : Split (ρ • t) P α β)

include hc hρ hl s

theorem align (w w' : Line V) (n : ℕ)
    (hw : ∀ j ≤ (0:ℤ), base t f g D ρ w j = 0)
    (hw' : ∀ j ≤ (0:ℤ), base t f g D ρ w' j = 0)
    (hp : P (state (ρ • t) f g D w' 0) = ((ρ • t)^n) (P (state (ρ • t) f g D w 0))) :
    ∀ j ≤ (0:ℤ), (w - delay n w') j = 0 := by
  let X := state (ρ • t) f g D
  have he (j : ℤ) (hj : j ≤ 0) : X w' j = (ρ • t) (X w' (j-1)) := by
    rw [show X w' j = _ from state_step hc hρ hl w' j,hw' _ (by omega),map_zero,add_zero]
  have hz : P (X (w - delay n w') 0) = 0 := by
    unfold X
    rw [map_sub,state_delay hc hρ hl,_root_.sub_apply,delay_apply,map_sub P,
      s.trace (X w') _ he n hp,sub_self]
  have hb : ‖past (base t f g D ρ (w - delay n w'))‖ ≤ 0 := by
    refine past_le _ le_rfl fun j hj => ?_
    rw [map_sub,base_delay hc hρ hl,_root_.sub_apply,delay_apply,hw _ hj,hw' _ (by omega),
      sub_self,norm_zero]
  apply past_zero
  exact (control_past hc hρ hl s _ hz).trans (mul_nonpos_of_nonneg_of_nonpos
    (priceBound_nonneg s) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
