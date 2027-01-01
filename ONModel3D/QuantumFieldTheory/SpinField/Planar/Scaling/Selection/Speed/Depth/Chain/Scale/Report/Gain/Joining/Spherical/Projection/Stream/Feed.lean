module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Renewal

/-! The extra source of a mixed graph enters through a bounded
sequence of outer readings. The returned diagram is the ordinary
finite renewal plus the response to this extra source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → E →L[ℝ] E) (F : V →L[ℝ] E) (D : V →L[ℝ] V) (r : E →L[ℝ] V)

def feed : ℕ → Line V →L[ℝ] E
  | 0 => 0
  | n+1 => ∑ j ∈ range n,
    (A j).comp (F.comp (D.comp (evalCLM ℝ ((n-j:ℕ):ℤ) + r.comp (feed (n-j)))))
termination_by n => n
decreasing_by omega

theorem step (n : ℕ) (x : E) (b : Line V) :
    renewal A F D r (n+1) x + feed A F D r (n+1) b =
      A n x + ∑ j ∈ range n, A j (F (D (b (n-j : ℕ) +
        r (renewal A F D r (n-j) x + feed A F D r (n-j) b)))) := by
  rw [renewal,feed,_root_.add_apply,_root_.sum_apply,_root_.sum_apply,
    add_assoc,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  change A j (F (D (r (renewal A F D r (n-j) x)))) +
    A j (F (D (b (n-j : ℕ) + r (feed A F D r (n-j) b)))) = _
  simp only [map_add]
  abel

variable {A} {T : Line E →L[ℝ] Line E} (ht : Causal T A)
    (x : E) (b w : Line V) (hw : ∀ j ≤ (0:ℤ), w j = 0)

include ht hw in
theorem forward (n : ℕ)
    (he : ∀ j : ℕ, 0 < j → j ≤ n → w j = D (b j + r (whole T F x w j))) :
    renewal A F D r n x + feed A F D r n b = whole T F x w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [renewal,feed,Nat.cast_zero,whole_zero F ht x w hw,_root_.zero_apply,add_zero]
      rfl
    | succ n =>
      rw [step,whole_succ F ht x w hw]
      refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
      rw [mem_range] at hj
      rw [ih (n-j) (by omega) (fun k hk hk' => he k hk (by omega)),he _ (by omega) (by omega)]

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
