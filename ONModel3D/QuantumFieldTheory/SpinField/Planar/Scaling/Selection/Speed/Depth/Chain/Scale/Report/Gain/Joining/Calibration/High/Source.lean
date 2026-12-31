module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Impulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Splice

/-! Start the reference recurrence at an arbitrary radial state. The
indexed mark chain is strictly causal and the unmarked recurrence
begins at index one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow.Slot
open scoped Ring

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t P : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {L ρ α β : ℝ}

def incoming (T : H →L[ℝ] H) (f : V →L[ℝ] H) (g : H →L[ℝ] V) (D : V →L[ℝ] V) :=
  Renew.markedSum (Line.move 0 (Renew.remainder f g D)) (Line.move 1 T)

variable (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hl : ρ ≤ L)

local notation "T" => (ρ • t)
local notation "Y" => incoming T f g D

include hc hρ hl

theorem incoming_causal :
    Causal Y (fun j => ρ^(j+1) • ((Flow.Channel.rest t f g D)^j*t)) := by
  have hs := Line.marked_series _ _ (shift_contract hc hρ hl)
  exact Causal.of_sum (hs.congr_fun fun j =>
    (Line.moving_term (Renew.remainder f g D) t ρ j).symm)

theorem incoming_step (x : H) (j : ℤ) :
    Y (Line.atom x) j = T (Y (Line.atom x) (j-1)) + T (Line.atom x (j-1)) -
      ((T).comp (f.comp D)) (g (Y (Line.atom x) (j-1))) := by
  let R := Line.move 0 (Renew.remainder f g D)
  let A := Line.move 1 T
  have hu : IsUnit (1-R*A) := swap R A (isUnit_one_sub_of_norm_lt_one (shift_contract hc hρ hl))
  let v := (1-R*A)⁻¹ʳ (Line.atom x)
  have he : v - R (A v) = Line.atom x :=
    congrArg (fun M : Line H →L[ℝ] Line H => M (Line.atom x)) (Ring.mul_inverse_cancel _ hu)
  have hx : A v = A (Line.atom x + R (A v)) := congrArg A (eq_add_of_sub_eq he)
  change T (v (j-1)) = _
  have h₁ := congrArg (fun w : Line H => w j) hx
  change T (v (j-1)) = T (Line.atom x (j-1) +
    Renew.remainder f g D (Y (Line.atom x) (j-1-0))) at h₁
  rw [h₁,sub_zero]
  change T (Line.atom x (j-1) + (Y (Line.atom x) (j-1) -
    f (D (g (Y (Line.atom x) (j-1)))))) = _
  rw [map_add,map_sub T,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  abel

theorem incoming_project (s : Split T P α β) (x : H) (w : Line V)
    (hw : ∀ j, base t f g D ρ w j = g (Y (Line.atom x) j)) :
    -P (state T f g D w 0) = P x := by
  let X := state T f g D w
  let Z := X + Y (Line.atom x)
  have he (j : ℤ) : Z j = T (Z (j-1)) + T (Line.atom x (j-1)) := by
    unfold Z X
    rw [_root_.add_apply,_root_.add_apply,map_add T,state_step hc hρ hl,hw,
      incoming_step hc hρ hl x j]
    abel
  have h₀ : Z 0 = X 0 := by
    unfold Z
    rw [_root_.add_apply,(incoming_causal hc hρ hl).before x le_rfl,add_zero]
  have h₁ : Z 1 = T (X 0 + x) := by
    rw [he,sub_self,h₀,Line.atom_apply,ite_eq_left rfl,map_add T]
  have h₂ (n : ℕ) : Z ((n:ℤ)+2) = T (Z ((n:ℤ)+1)) := by
    rw [he,show (n:ℤ)+2-1 = n+1 by omega,Line.atom_apply,ite_eq_right (by omega),
      map_zero,add_zero]
  have hu := s.future Z _ h₁ h₂
  rw [map_add] at hu
  exact neg_eq_of_add_eq_zero_right hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
