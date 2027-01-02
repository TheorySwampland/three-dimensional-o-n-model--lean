module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Spend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the largest short-arm volume and the two formal inverse bounds before choosing the comparison precision. Neither charge depends on the depth used for the final measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Network Filter Real Meet
open Network.Flow (Frame)
open Actual.Ancestor.Shift.Scale (Bounded constant)
open Reconcile.Projection (changePrice bounded_change)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {g : Filter ℕ} {w U : ℕ → ℝ} {K : ℝ}

def fee (F : Frame κ) (w : ℕ → ℝ) (b k s : ℕ) :=
  (F.ratio.val^3)^(2*depth w b s) * (total F.ends * ((k:ℝ)+1))

omit [Fintype κ] in
theorem volume (hw : PositiveScale g w) (F : Frame κ) (b : ℕ) :
    Bounded g w (fun s => (F.ratio.val^3)^(2*depth w b s)) := by
  have hb := log_nonneg F.ratio_ge
  refine ⟨6*((b:ℝ)+1)*log F.ratio.val,by positivity,?_⟩
  filter_upwards [hw.upper_depth b] with s hs
  refine ⟨pow_nonneg (pow_nonneg F.ratio.property.le _) _,?_⟩
  rw [← exp_log (pow_pos (pow_pos F.ratio.property 3) (2*depth w b s)),log_pow,log_pow,
    exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs hb]

theorem budget (hw : PositiveScale g w) (F : Frame κ) (b k : ℕ) :
    Bounded g w (fee F w b k) :=
  (volume hw F b).mul (constant hw (mul_nonneg (total_nonneg _) (by positivity)))

theorem accuracy (hw : PositiveScale g w) (F : Frame κ) (b k M : ℕ)
    (hK : 0 ≤ K) (hU : Bounded g w U) :
    ∃ E : ℕ, ∀ᶠ s in g, fee F w b k s * w s^E ≤ 1 ∧
      changePrice κ k (K+5) (U s+1) * (fee F w b k s * w s^E) ≤ w s^M := by
  have h₁ := budget hw F b k
  have h₂ := bounded_change (κ := κ) hw k (show 0 ≤ K+5 by positivity)
    (hU.add (constant hw zero_le_one) hw)
  obtain ⟨E,hh⟩ := (((constant hw zero_le_one).add h₂ hw).mul h₁).spend hw M
  obtain ⟨_,_,h₁⟩ := h₁
  obtain ⟨_,_,h₂⟩ := h₂
  refine ⟨E,?_⟩
  filter_upwards [hh,hw.pos,hw.zero.eventually_le_const zero_lt_one,h₁,h₂]
    with s hs ht hu hp hq
  have hn := mul_nonneg hp.1 (pow_nonneg ht.le E)
  rw [mul_assoc,add_mul,one_mul] at hs
  have hv := hs.trans (Actual.Lattice.accuracy ht (M+1))
  exact ⟨((le_add_of_nonneg_right (mul_nonneg hq.1 hn)).trans hv).trans (pow_le_one₀ ht.le hu),
    ((le_add_of_nonneg_left hn).trans hv).trans (pow_le_pow_of_le_one ht.le hu (Nat.le_succ M))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
