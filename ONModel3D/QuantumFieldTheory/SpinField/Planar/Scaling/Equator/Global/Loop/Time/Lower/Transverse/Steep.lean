module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Motion
public import UniqueCFT.Entropy.Pulse.FrameMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spacelike separation of transverse copies survives short null translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {A B : H →L[ℂ] H} {C D : Set Point}

/-- A set on one time slice whose transverse coordinate is a small Lipschitz graph. -/
def Steep (C : Set Point) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p.1-q.1 = p.2.2-q.2.2 ∧ |p.2.1-q.2.1| ≤ |p.1-q.1|/4

theorem space_bound {a b t : ℝ} (hb : |b| ≤ |a|/4)
    {x : ℝ} (hx : 2*|t| < |x|) : 0 < a*(a-t)+(x+b)^2 := by
  rcases lt_or_ge |t| |a| with h|h
  · have hh : 0 < a*(a-t) := by
      rcases lt_abs.mp h with h|h
      · exact mul_pos ((abs_nonneg _).trans_lt h) (sub_pos.mpr ((le_abs_self _).trans_lt h))
      · have hh := neg_le_abs t
        exact mul_pos_of_neg_of_neg (by linarith [abs_nonneg t]) (by linarith)
    exact add_pos_of_pos_of_nonneg hh (sq_nonneg _)
  · have ht : |t| < |x+b| := by
      have hh := abs_sub (x+b) b
      rw [add_sub_cancel_right] at hh
      linarith [abs_nonneg t]
    nlinarith [sq_lt_sq.mpr ht,sq_nonneg (2*a-t),sq_nonneg t]

def side (a : ℝ) : Point := (0,a,0)

theorem continuous_side : Continuous side := by unfold side; fun_prop

theorem continuous_null (t : ℝ) : Continuous (nullMove 0 0 t) := by unfold nullMove; fun_prop

theorem vertical_formula (t : ℝ) (p : Point) : nullMove 0 0 t p = (p.1,p.2.1,p.2.2+t) := by
  simp [nullMove]

theorem Steep.space (hs : Steep C) (a b t : ℝ) (h : 2*|t| < |a-b|) :
    ∀ p ∈ (· + side a) '' C, ∀ q ∈ nullMove 0 0 t '' ((· + side b) '' C), spacelike p q := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  obtain ⟨he,hh⟩ := hs p hp q hq
  rw [vertical_formula]
  change 0 < (p.1+0-(q.1+0))*(p.2.2+0-(q.2.2+0+t))+(p.2.1+a-(q.2.1+b))^2
  simp only [add_zero]
  rw [show p.2.2 - (q.2.2+t) = p.1-q.1-t by linarith,
    show p.2.1+a-(q.2.1+b) = a-b+(p.2.1-q.2.1) by ring]
  exact space_bound hh h

theorem Steep.null (hs : Steep C) (t : ℝ) : Steep (nullMove 0 0 t '' C) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  simpa [vertical_formula] using hs p hp q hq

theorem Steep.reflect (hs : Steep C) : Steep (railFrame 0 '' C) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  obtain ⟨he,hh⟩ := hs p hp q hq
  simp only [railFrame]
  refine ⟨by linarith,?_⟩
  rw [show 0-p.2.2-(0-q.2.2) = -(p.1-q.1) by linarith,abs_neg]
  exact hh

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
