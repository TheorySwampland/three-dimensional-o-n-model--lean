module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Smear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial bound on the double heat factors gives a uniform
power bound along the boundary ray and a uniform bound on each Wick path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection.Entire.Energy.Insertion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ} {A : ℝ}
    {B : ℕ → Fin k → E →L[ℂ] E}

def Controlled (C : ℂ → E →L[ℂ] E) (B : ℕ → Fin k → E →L[ℂ] E) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ (n : ℕ) (i : Fin k) (s : ℝ), 0 < s → s ≤ 1 →
    ‖damp C s (B n i)‖ ≤ A*s^(-(2:ℝ))

variable (h : Clock C Ω) (hc : Controlled C B A)

include h hc

theorem Clock.path_bound {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ n (X : Config 2 k) z, z ∈ Ordered.domain X ε →
      ‖amplitude C Ω (B n) (Ordered.path X ε z)‖ ≤ R := by
  let s := min (ε/4) 1
  have hs : 0 < s := lt_min (by positivity) one_pos
  have hR := mul_nonneg hc.1 (Real.rpow_nonneg hs.le (-(2:ℝ)))
  refine ⟨(A*s^(-(2:ℝ)))^k,fun n X z hz =>
    h.damped_bound hs.le hR _ _ (fun i => ?_) (fun i => hc.2 n i s hs (min_le_right _ _))⟩
  exact le_trans (by dsimp only [s]; linarith only [min_le_left (ε/4) (1:ℝ)])
    (gaps_path he hz i).le

theorem Clock.tube_bound (n : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (X : Config 2 k) :
    ‖amplitude C Ω (B n) (approach X (steps k) t)‖ ≤
      (A*16)^k * t^(-(2*(k:ℝ))) := by
  have hs : 0 < t/4 := by positivity
  have hs' : t/4 ≤ 1 := by linarith only [ht₁]
  have hR := mul_nonneg hc.1 (Real.rpow_nonneg hs.le (-(2:ℝ)))
  have hg (i : Fin k) : 2*(t/4) ≤ (gaps (approach X (steps k) t) i).im := by
    rw [gaps_approach]
    have hi : (increments (fun j => (X j 0 : ℂ)) i).im = 0 := by
      unfold increments
      split <;> simp
    simp only [Complex.add_im,hi,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    linarith only [ht]
  refine (h.damped_bound hs.le hR _ _ hg (fun i => hc.2 n i _ hs hs')).trans_eq ?_
  have he : (t/4)^(-(2:ℝ)) = 16*t^(-(2:ℝ)) := by
    rw [Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    ring
  rw [he,← mul_assoc,mul_pow (A*16),← Real.rpow_mul_natCast ht.le,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
