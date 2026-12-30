module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Point
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on each changed entry gives a comparison of squared row
variations. Averaging charges only the two mean square errors and the
fourth moment of the target tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair

open MeasureTheory
open Draw (variation)
open UniqueCFT.Report (Law)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D U : E → Law A} {C R ε N P a b : ℝ}

def error (D U : E → Law A) (w : A) (x : E) := (U x).mass w - (D x).mass w

structure Change (D U : E → Law A) (C R ε : ℝ) : Prop where
  diff : ∀ w, Differentiable ℝ (error D U w)
  slope : ∀ w x, ‖fderiv ℝ (error D U w) x‖ ≤ C
  small : ∀ w x, ‖x‖ ≤ R → ‖fderiv ℝ (error D U w) x‖ ≤ ε

private theorem row (h : Change D U C (P*N) ε) (hN : 0 < N) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (x y z : E) :
    variation (U x) (U (b • y)) ^ 2 ≤ 2 * variation (D x) (D (b • y)) ^ 2 +
      4 * (Fintype.card A : ℝ)^2 * (C^2 * ‖x-a • y‖^2 +
        price C N ε (‖y-z‖^2) (‖z‖^4) * (a-b)^2) := by
  let e (w : A) := |error D U w x - error D U w (b • y)|
  let K := C^2 * ‖x-a • y‖^2 + price C N ε (‖y-z‖^2) (‖z‖^4) * (a-b)^2
  have ht : variation (U x) (U (b • y)) ≤ variation (D x) (D (b • y)) + ∑ w, e w := by
    rw [variation,variation,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le ((D x).mass w - (D (b • y)).mass w)
      (error D U w x - error D U w (b • y)))
    unfold error
    ring
  have hs : (∑ w, e w)^2 ≤ (Fintype.card A : ℝ)^2 * (2*K) := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := e)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ (2*K) fun w _ => ?_)
      (Nat.cast_nonneg _)).trans_eq ?_
    · exact point (h.diff w) (h.slope w) (h.small w) hN ha hb x y z
    · rw [Finset.card_univ,nsmul_eq_mul,sq,mul_assoc]
  have hn : 0 ≤ variation (U x) (U (b • y)) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change _ ≤ 2 * variation (D x) (D (b • y)) ^ 2 + 4 * (Fintype.card A : ℝ)^2 * K
  linarith only [pow_le_pow_left₀ hn ht 2,hs,sq_nonneg (variation (D x) (D (b • y)) - ∑ w, e w)]

theorem mean (hD : ∀ w, Continuous (fun x => (D x).mass w)) (h : Change D U C (P*N) ε)
    (hN : 0 < N) (ha : |a| ≤ P) (hb : |b| ≤ P)
    {π : State} {X Y Z : Ω → E} (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z)
    {τ V u : ℝ} (hv : (∫ σ, ‖Z σ‖^4 ∂π.toMeasure) ≤ V)
    (ht : (∫ σ, ‖Y σ-Z σ‖^2 ∂π.toMeasure) ≤ τ)
    (hu : (∫ σ, ‖X σ-a • Y σ‖^2 ∂π.toMeasure) ≤ u) :
    (∫ σ, variation (U (X σ)) (U (b • Y σ)) ^ 2 ∂π.toMeasure) ≤
      2 * (∫ σ, variation (D (X σ)) (D (b • Y σ)) ^ 2 ∂π.toMeasure) +
      4 * (Fintype.card A : ℝ)^2 * (C^2 * u + price C N ε τ V * (a-b)^2) := by
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f π.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd : Integrable (fun σ => variation (D (X σ)) (D (b • Y σ)) ^ 2) π.toMeasure :=
    hi ((continuous_finsetSum _ fun w _ =>
      (((hD w).comp hx).sub ((hD w).comp (hy.const_smul b))).abs).pow 2)
  have hx' : Integrable (fun σ => ‖X σ - a • Y σ‖^2) π.toMeasure := hi ((hx.sub (hy.const_smul a)).norm.pow 2)
  have hy' : Integrable (fun σ => ‖Y σ - Z σ‖^2) π.toMeasure := hi ((hy.sub hz).norm.pow 2)
  have hz' : Integrable (fun σ => ‖Z σ‖^4) π.toMeasure := hi (hz.norm.pow 4)
  have hp : Integrable (fun σ => price C N ε (‖Y σ-Z σ‖^2) (‖Z σ‖^4)) π.toMeasure :=
    (integrable_const _).add (((hy'.const_mul _).add (hz'.const_mul _)).const_mul _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hd.const_mul 2).add (((hx'.const_mul (C^2)).add (hp.mul_const ((a-b)^2))).const_mul
      (4 * (Fintype.card A : ℝ)^2))) (.of_forall fun σ => row h hN ha hb (X σ) (Y σ) (Z σ))).trans ?_
  rw [integral_add' (hd.const_mul _) (((hx'.const_mul _).add (hp.mul_const _)).const_mul _),
    integral_const_mul,integral_const_mul,integral_add' (hx'.const_mul _) (hp.mul_const _),
    integral_const_mul,integral_mul_const]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) (by positivity))
  unfold price
  rw [integral_add (integrable_const _) (show Integrable
      (fun σ => C^2*(4*‖Y σ-Z σ‖^2+16/N^2*‖Z σ‖^4)) π.toMeasure from
        ((hy'.const_mul _).add (hz'.const_mul _)).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_add (hy'.const_mul _) (hz'.const_mul _),
    integral_const_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ht (by norm_num)) (mul_le_mul_of_nonneg_left hv (by positivity)))
      (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair
end
