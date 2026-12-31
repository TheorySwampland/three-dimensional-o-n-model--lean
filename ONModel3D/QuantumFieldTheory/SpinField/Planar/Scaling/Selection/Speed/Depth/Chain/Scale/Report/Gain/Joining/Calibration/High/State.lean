module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Resolvent

/-! Realize the unperturbed ladder convolution with one state in the
radial Hilbert space. The forcing at time n first enters at time n+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow.Slot
open Line
open scoped Ring

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def state (T : H →L[ℝ] H) (f : V →L[ℝ] H) (g : H →L[ℝ] V) (D : V →L[ℝ] V) :=
  (Renew.markedSum (move 0 (Renew.remainder f g D)) (move 1 T)).comp (move 0 f)

def base (t : H →L[ℝ] H) (f : V →L[ℝ] H) (g : H →L[ℝ] V) (D : V →L[ℝ] V) (ρ : ℝ) :=
  move 0 (g.comp f) - series ρ (marked t f g D)

omit [CompleteSpace H] in
private theorem feedback {T R : Line H →L[ℝ] Line H} (hu : IsUnit (1 - R*T)) (x : Line H) :
    Renew.markedSum R T x = T (x + R (Renew.markedSum R T x)) := by
  let y := (1-R*T)⁻¹ʳ x
  have he : y - R (T y) = x :=
    congrArg (fun L : Line H →L[ℝ] Line H => L x) (Ring.mul_inverse_cancel _ hu)
  exact congrArg T (eq_add_of_sub_eq he)

variable {t : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {L ρ : ℝ} (hc : Flow.Control t f g D L) (hρ : 0 ≤ ρ) (hL : ρ ≤ L)
    (w : Line V) (n : ℤ)

local notation "X" => state (ρ • t) f g D
local notation "Z" => base t f g D ρ

include hc hρ hL

theorem base_apply : Z w n = g (f (w n)) - g (X w n) := by
  rw [base,series_eq hc hρ hL]
  change g (f (w (n-0))) - g (X w (n-0)) = _
  rw [sub_zero]

theorem recover : w n = D (Z w n + g (X w n)) := by
  rw [base_apply hc hρ hL,sub_add_cancel]
  exact (congrArg (fun T : V →L[ℝ] V => T (w n)) hc.dual).symm

theorem state_step :
    X w n = (ρ • t) (X w (n-1)) + ((ρ • t).comp (f.comp D)) (Z w (n-1)) := by
  have h := shift_contract hc hρ hL
  have hu : IsUnit (1 - move 0 (Renew.remainder f g D) * move 1 (ρ • t)) :=
    swap _ _ (isUnit_one_sub_of_norm_lt_one h)
  have hh := congrArg (fun x : Line H => x n) (feedback hu (move 0 f w))
  change X w n = (ρ • t) (f (w (n-1-0)) + Renew.remainder f g D (X w (n-1-0))) at hh
  rw [sub_zero] at hh
  refine hh.trans ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_add]
  refine congrArg (ρ • t) ?_
  change f (w (n-1)) + (X w (n-1) - f (D (g (X w (n-1))))) = _
  rw [recover hc hρ hL w (n-1),map_add,map_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
