module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two separated horizontal intervals contain every point of
the thin band outside the middle strip. The signed horizontal
coordinate handles both frame orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Corner.Thin (slit)

def leftEnd (f : Frame) (R l : ℝ) := f.hand*(-l/3-l/10^10-4*R)
def rightEnd (f : Frame) (R l : ℝ) := f.hand*(-l/3+l/10^10+4*R)
def first (f : Frame) (R l : ℝ) := slit (leftEnd f R l) (4*R) (100*R^2)
def last (f : Frame) (R l : ℝ) := slit (rightEnd f R l) (4*R) (100*R^2)

variable {f : Frame} {R l : ℝ} {z : ℂ}

theorem hand_abs (f : Frame) : |f.hand| = 1 := by
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,f.hh,one_pow]

theorem signed_gap (f : Frame) (x y : ℝ) : |x-f.hand*y| = |f.hand*x-y| := by
  rw [← one_mul |x-f.hand*y|,← hand_abs f,← abs_mul,mul_sub,← mul_assoc,← sq,f.hh,one_mul]

namespace Strip

variable (h : Strip f R l)
include h

theorem plane_bound (hz : z ∈ band f R) : |f.hand*(quarterTurn z).re| ≤ 2*R := by
  rw [abs_mul,hand_abs,one_mul,quarter_real,abs_neg]
  exact (Complex.abs_im_le_norm _).trans (h.plane hz.1)

theorem left_slit (hz : z ∈ band f R) (ht : coord f (stereo z)+l/3 ≤ -(l/10^9)) :
    quarterTurn z ∈ first f R l := by
  refine ⟨?_,h.height hz⟩
  rw [leftEnd,signed_gap]
  exact abs_lt.mpr (by constructor <;> linarith only [h.gap,h.width.1,h.width.2,
    h.size.1,(abs_le.mp (h.error hz.1)).2,(abs_le.mp (h.plane_bound hz)).1,ht])

theorem right_slit (hz : z ∈ band f R) (ht : l/10^9 ≤ coord f (stereo z)+l/3) :
    quarterTurn z ∈ last f R l := by
  refine ⟨?_,h.height hz⟩
  rw [rightEnd,signed_gap]
  exact abs_lt.mpr (by constructor <;> linarith only [h.gap,h.width.1,h.width.2,
    h.size.1,(abs_le.mp (h.error hz.1)).1,(abs_le.mp (h.plane_bound hz)).2,ht])

theorem slit_pair (hz : z ∈ band f R) (ht : ¬ |coord f (stereo z)+l/3| < l/10^9) :
    quarterTurn z ∈ first f R l ∪ last f R l := by
  rcases le_abs.mp (le_of_not_gt ht) with hh|hh
  · exact .inr (h.right_slit hz hh)
  exact .inl (h.left_slit hz (by linarith only [hh]))

theorem slit_bounds :
    |leftEnd f R l| ≤ 1/10 ∧ |rightEnd f R l| ≤ 1/10 ∧
    4*R+4*R+1000000*(l/10^18) ≤ |leftEnd f R l-rightEnd f R l| := by
  unfold leftEnd rightEnd
  rw [← mul_sub,abs_mul,abs_mul,abs_mul,hand_abs,one_mul,one_mul,one_mul]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,le_trans ?_ (neg_le_abs _)⟩ <;>
    linarith only [h.width.1,h.width.2,h.size.1,h.size.2]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
