module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common amount of heat can be taken from every gap and placed
on both sides of every insertion. This is an exact vector identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Complex
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {s R : ℝ}

def damp (C : ℂ → E →L[ℂ] E) (s : ℝ) (B : E →L[ℂ] E) :=
  C ((s:ℂ)*I) * B * C ((s:ℂ)*I)

theorem remaining {z : ℂ} (hz : 2*s ≤ z.im) : 0 ≤ (z - 2*(s:ℂ)*I).im := by
  simpa using (sub_nonneg.mpr hz)

variable (h : Clock C Ω) (hs : 0 ≤ s)

include h hs

theorem Clock.split_time {z : ℂ} (hz : 2*s ≤ z.im) :
    C z = C ((s:ℂ)*I) * C (z - 2*(s:ℂ)*I) * C ((s:ℂ)*I) := by
  have hi : 0 ≤ ((s:ℂ)*I).im := by simpa using hs
  rw [← h.add hi (remaining hz),← h.add (add_nonneg hi (remaining hz)) hi]
  congr 1
  ring

theorem Clock.split_chain {n : ℕ} (z : Fin n → ℂ) (B : Fin n → E →L[ℂ] E)
    (hz : ∀ i, 2*s ≤ (z i).im) :
    chain C Ω n z B = C ((s:ℂ)*I)
      (chain C Ω n (fun i => z i - 2*(s:ℂ)*I) (fun i => damp C s (B i))) := by
  induction n with
  | zero =>
    rw [chain,chain,h.fixed (by simpa using hs)]
  | succ n ih =>
    rw [chain,chain,ih (Fin.tail z) (Fin.tail B) (fun i => hz i.succ),h.split_time hs (hz 0)]
    rfl

theorem Clock.damped_bound (hr : 0 ≤ R) {n : ℕ}
    (z : Fin n → ℂ) (B : Fin n → E →L[ℂ] E)
    (hz : ∀ i, 2*s ≤ (z i).im) (hb : ∀ i, ‖damp C s (B i)‖ ≤ R) :
    ‖⟪Ω,chain C Ω n z B⟫_ℂ‖ ≤ R^n := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h.unit,one_mul,h.split_chain hs z B hz]
  exact (h.short (by simpa using hs) _).trans
    (h.chain_bound hr _ _ (fun i => remaining (hz i)) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
