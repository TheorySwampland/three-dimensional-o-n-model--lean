module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
import Mathlib.Tactic.Linarith

/-! # Four separated mutual costs at a fixed lattice radius

No limit is taken. The same formula holds for zero-length wings. Each
of its four mutual costs has a geometric separation of at least twice
the chosen half width of the slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

def trial (S : Finset Sweep.Site → ℝ) (r v w l ε : ℝ) :=
  charge S (left r v l) (K r ε ∪ L r ε) (right r w l)

theorem trial_eq (S : Finset Sweep.Site → ℝ) (r v w l ε : ℝ) :
    trial S r v w l ε = mutualCost S (A r v l ε) (B r w l ε) -
      mutualCost S (K r ε) (B r w l ε) - mutualCost S (A r v l ε) (L r ε) +
      mutualCost S (K r ε) (L r ε) :=
  four S (window_K ..) (window_left ..) (window_L ..) (window_right ..)

theorem trial_le (hs : StripEntropy S b) (hr : 0 < r) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (he : 0 < ε) (hl : ε ≤ l) :
    trial S r v w l ε ≤ mutualCost S (A r v l ε) (B r w l ε) := by
  refine charge_le hs (window_K ..) (window_left ..) (window_L ..) (window_right ..)
    (Set.disjoint_left.mpr fun z hx hy => ?_)
  have h₁ := (bound_A hr hv hl hx).2.1
  have h₂ := (bound_B hr hw hl hy).1
  linarith only [h₁,h₂,mul_pos he hr]

theorem trial_nonneg (hs : Submodular S) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ trial S r v w l ε :=
  charge_nonneg hs (window_left ..) (window_right ..)
    ((apart_wings hr hv hw).mono inter_subset_left inter_subset_left)

theorem distance (hr : 0 < r) (hl : ε ≤ l) {x y : ℂ}
    (hx : x ∈ A r v l ε) (hy : y ∈ B r w l ε) :
    2 * ε * r ≤ dist x y := by
  rw [dist_comm, dist_eq_norm]
  refine le_trans ?_ (Complex.re_le_norm (y-x))
  rw [Complex.sub_re]
  linarith only [left_re hr hl hx,right_re hr hl hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot
end
