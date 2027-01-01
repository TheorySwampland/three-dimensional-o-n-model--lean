module

public import StressTensor.Unitarity.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Extract a row of spin one less using the cubic relation on triples.
The normalization is immaterial except for its nonzero trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open StressTensor.Unitarity
open StressTensor.Unitarity.Angular (Row e₀ e₁ e₂)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ} {v : E}

def lower (s : ℝ) (w : Row E) : Row E :=
  A.L (A.L w) + (1-s) • A.L w - s • w

theorem lower_eigen {w : Row E} (hw : A.M w = (s*(s+1)) • w) :
    A.L (lower A s w) = (-(s+1)) • lower A s w := by
  have h := A.cubic w
  rw [hw,map_smul] at h
  have h' : A.L (A.L (A.L w)) = (s*(s+1)) • A.L w + (s*(s+1)) • w -
      A.L w - (2:ℝ) • A.L (A.L w) := by rw [← h,add_sub_cancel_right,add_sub_cancel_right]
  rw [lower,map_sub,map_add,map_smul,map_smul,h']
  module

theorem lower_trace (hc : A.C v = (s*(s+1)) • v) :
    Angular.trace (lower A s) v = (s*(2*s-1)) • v := by
  have he : Angular.trace (lower A s) v = (2:ℝ) • A.C v - (3*s) • v := by
    simp [Angular.trace,lower,Angular.C,Angular.L_apply,e₀,e₁,e₂]
    module
  rw [he,hc]
  module

theorem lower_nonzero (hv : v ≠ 0) (hs : 1 ≤ s) (hc : A.C v = (s*(s+1)) • v) :
    ∃ w : Row E, A.M w = (s*(s+1)) • w ∧ lower A s w ≠ 0 := by
  by_contra! h
  have h₀ := h (e₀ v) (by simp [e₀,Angular.M,hc])
  have h₁ := h (e₁ v) (by simp [e₁,Angular.M,hc])
  have h₂ := h (e₂ v) (by simp [e₂,Angular.M,hc])
  have ht := lower_trace A hc
  rw [Angular.trace,h₀,h₁,h₂] at ht
  have hn : 0 < s*(2*s-1) := mul_pos (zero_lt_one.trans_le hs) (by linarith only [hs])
  exact smul_ne_zero hn.ne' hv (by simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using ht.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
