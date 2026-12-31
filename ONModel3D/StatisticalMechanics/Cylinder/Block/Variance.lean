module

public import ONModel3D.StatisticalMechanics.Cylinder.Block.Weighted
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Continuity
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Variance
import ONModel3D.StatisticalMechanics.Cylinder.Radial.Pairing
import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Result
import Mathlib.Tactic

/-! Bound the full variance by the residual and the projected derivative.
The latter uses the same representative map for every visible component. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open MeasureTheory ProbabilityTheory
open Sign (Space period)
open Conditional.Form (value F continuous_value continuous_F blind_F)

variable {N L : ℕ+} {β h K S A B : ℝ} {r n : ℕ} [NeZero r]

theorem combine {v V C : ℝ} (N L : ℕ+) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hv : v ≤ 2 * (A * V + N.val * (C * V * (L.val:ℝ) ^ (19/20:ℝ)))) :
    v ≤ Radial.strength N A C * V * (L.val:ℝ) ^ (19/20:ℝ) := by
  have hl : 1 ≤ (L.val:ℝ) ^ (19/20:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast L.pos) (by norm_num)
  unfold Radial.strength
  linarith only [hv, le_mul_of_one_le_right (mul_nonneg hA hV) hl]

theorem variance_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hK : 0 < K) (hA : 0 ≤ A)
    (hn : 0 < n) (hnL : (n:ℝ) ≤ (L.val:ℝ) ^ (37/40:ℝ))
    (hh : 1 ≤ h * Fintype.card (Space r L))
    {d : Space r L → Space r L → ℝ} {w : Space r L → ℝ}
    {f : Fin N → (Space r L → Spin N) → Space r L → ℝ} :
    let p := period r L
    let μ := Ghost.law N β p h
    Radial.Resistance μ β h p (Sign.field β p h) (Sign.conduct β p h) K →
    (∫ σ, (value d w σ - F d w β p h σ)^2 ∂μ) ≤ A * Fintype.card (Space r L) →
    (∀ c, c ≠ 0 → ∃ C D, Parts.Input β p h c d w (f c) C D S) →
    (∀ c, c ≠ 0 → Fourth μ p L.val n (Sign.field β p h) (f c) B) →
    variance (value d w) μ ≤ Radial.strength N A (factor r (max K B)) *
      Fintype.card (Space r L) * (L.val:ℝ) ^ (19/20:ℝ) := by
  intro p μ hR he hi hb
  have h0 : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (Nat.cast_nonneg _)
  have hF := continuous_F (N := N) d w β p h
  have hblind := blind_F (N := N) d w β p h
  have hcost : 0 ≤ factor r (max K B) := sq_nonneg _
  refine combine N L hA (Nat.cast_nonneg _) (Radial.split_variance hF (continuous_value d w) he ?_)
  refine Ghost.variance hN hβ h0 (by positivity) hF hblind f (Radial.pairing hF hblind f ?_) ?_
  · intro c hc i
    obtain ⟨_,_,hI⟩ := hi c hc
    exact ⟨hI.continuous_f i,hI.blind_f i,hI.changes_F i⟩
  · intro c hc v hv
    obtain ⟨_,_,hI⟩ := hi c hc
    exact weighted hR hK (hb c hc) hn hnL hh (continuous_pi Sign.continuous_field)
      (continuous_pi fun i => continuous_pi (Sign.continuous_conduct i))
      (continuous_pi hI.continuous_f) v hv

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
