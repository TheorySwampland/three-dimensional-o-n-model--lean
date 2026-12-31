module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Split

/-! Test the fixed cutoff on a column impulse. Boundedness on positive
indices determines its low value at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow.Slot Filter BoundedContinuousFunction
open scoped Topology

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t P : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {L ρ α β : ℝ}

omit [CompleteSpace H] in
theorem Split.future (s : Split t P α β) (x : Line H) (y : H)
    (hi : x 1 = t y) (he : ∀ n : ℕ, x ((n:ℤ)+2) = t (x ((n:ℤ)+1))) :
    P y = 0 := by
  have ha := s.back.1
  have h (n : ℕ) : ‖P y‖ ≤ α^(n+1) * ‖P (x ((n:ℤ)+1))‖ := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_add,zero_add,hi,s.commute,pow_one]
      exact s.low _
    | succ n ih =>
      rw [Nat.cast_succ,show (n:ℤ)+1+1 = n+2 by omega,he,s.commute,pow_succ _ (n+1),mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (s.low _) (by positivity))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ha s.back.2).mul_const
    (α * (‖P‖ * ‖x‖))
  rw [zero_mul] at ht
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [← mul_assoc,← pow_succ]
  exact (h n).trans (mul_le_mul_of_nonneg_left
    (P.le_opNorm_of_le (x.norm_coe_le_norm _)) (by positivity))

variable (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hl : ρ ≤ L)

include hc hρ hl

theorem state_origin (b : V) : state (ρ • t) f g D (Line.atom b) 0 = 0 := by
  let R := Renew.remainder f g D
  let u := Line.move 0 f (Line.atom b)
  have hs := (evalCLM ℝ (0:ℤ)).hasSum ((ContinuousLinearMap.apply ℝ (Line H) u).hasSum
    (Line.marked_series _ _ (shift_contract hc hρ hl)))
  refine hs.unique (hasSum_zero.congr_fun fun n => ?_)
  change ((Line.move 1 (ρ • t) * Line.move 0 R)^n * Line.move 1 (ρ • t)) u 0 = 0
  rw [Line.moving_term,Line.move_apply]
  unfold u
  rw [Line.move_apply,Line.atom_apply,ite_eq_right (by omega),map_zero,map_zero]

theorem impulse (s : Split (ρ • t) P α β) (b : V) (w : Line V)
    (hw : base t f g D ρ w = series ρ (marked t f g D) (Line.atom b)) :
    -P (state (ρ • t) f g D w 0) = P (f b) := by
  let z := w + Line.atom b
  let X := state (ρ • t) f g D z
  have hz : base t f g D ρ z = Line.move 0 (g.comp f) (Line.atom b) := by
    unfold z
    rw [map_add,hw,base,_root_.sub_apply,add_sub_cancel]
  have hi : X 1 = (ρ • t) (X 0 + f b) := by
    have hd : D (g (f b)) = b := congrArg (fun L : V →L[ℝ] V => L b) hc.dual
    rw [show X 1 = _ from state_step hc hρ hl z 1,hz,sub_self,Line.move_apply,sub_zero,
      Line.atom_apply,ite_eq_left rfl,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hd,map_add (ρ • t)]
  have he (n : ℕ) : X ((n:ℤ)+2) = (ρ • t) (X ((n:ℤ)+1)) := by
    rw [show X ((n:ℤ)+2) = _ from state_step hc hρ hl z _,hz,Line.move_apply,
      Line.atom_apply,ite_eq_right (by omega),map_zero,map_zero,add_zero,
      show (n:ℤ)+2-1 = n+1 by omega]
  have hu := s.future X _ hi he
  have hx : X 0 = state (ρ • t) f g D w 0 := by
    unfold X z
    rw [map_add,_root_.add_apply,state_origin hc hρ hl,add_zero]
  rw [map_add,hx] at hu
  exact (neg_eq_of_add_eq_zero_right hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
