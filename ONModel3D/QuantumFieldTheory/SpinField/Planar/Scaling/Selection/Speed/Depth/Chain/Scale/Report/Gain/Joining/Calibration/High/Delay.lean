module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.State

/-! Delay both sides of a bilateral convolution. The code uses delays
toward larger indices, including when the original index is negative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow.Slot

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def delay (n : ℕ) : Line E →L[ℝ] Line E := Line.move n 1

theorem delay_apply (x : Line E) (n : ℕ) (j : ℤ) : delay n x j = x (j - n) := rfl

theorem move_delay (k : ℤ) (A : E →L[ℝ] G) (n : ℕ) (x : Line E) :
    Line.move k A (delay n x) = delay n (Line.move k A x) := by
  apply BoundedContinuousFunction.ext
  intro j
  rw [Line.move_apply,delay_apply,delay_apply,Line.move_apply,sub_right_comm]

theorem delay_sum {A : ℕ → E →L[ℝ] G} {T : Line E →L[ℝ] Line G}
    (hs : HasSum (fun j : ℕ => Line.move ((j:ℤ)+1) (A j)) T) (n : ℕ) (x : Line E) :
    T (delay n x) = delay n (T x) := by
  have hl := (ContinuousLinearMap.apply ℝ (Line G) (delay n x)).hasSum hs
  have hr := (delay n).hasSum ((ContinuousLinearMap.apply ℝ (Line G) x).hasSum hs)
  exact hl.unique (hr.congr_fun fun j => move_delay _ _ _ _)

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {L ρ : ℝ} (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hl : ρ ≤ L)

include hc hρ hl

theorem state_delay (n : ℕ) (w : Line V) :
    state (ρ • t) f g D (delay n w) = delay n (state (ρ • t) f g D w) := by
  let R := Renew.remainder f g D
  have hs := Line.marked_series _ _ (shift_contract hc hρ hl)
  rw [state,ContinuousLinearMap.comp_apply,move_delay,ContinuousLinearMap.comp_apply]
  refine delay_sum (A := fun j => ρ^(j+1) • ((t*R)^j*t)) ?_ _ _
  exact hs.congr_fun fun j => (Line.moving_term R t ρ j).symm

theorem base_delay (n : ℕ) (w : Line V) :
    base t f g D ρ (delay n w) = delay n (base t f g D ρ w) := by
  apply BoundedContinuousFunction.ext
  intro j
  rw [base_apply hc hρ hl,state_delay hc hρ hl,delay_apply,delay_apply,delay_apply,
    base_apply hc hρ hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
