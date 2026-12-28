module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Actual
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-! A sum over the child cells controls the difference of the
deterministic centers as well. At dimensions below three quarters
its cost can be absorbed in the private noise estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open MeasureTheory Layer.Match
open Layer.Band.Tree (one child)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

def fee (B J I : Type) [Fintype B] [Fintype J] [Fintype I] (L b : ℝ) :=
  linear B J L (charge I b) * charge I b + single B I L b

theorem fee_nonneg (B J I : Type) [Fintype B] [Fintype J] [Fintype I] (L b : ℝ) :
    0 ≤ fee B J I L b :=
  add_nonneg (mul_nonneg (linear_nonneg _ _ _ (charge_nonneg _ _))
    (charge_nonneg _ _)) (single_nonneg _ _ _ _)

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    {o : Site} {l m : ℕ} {P Q : Sensor A o l}
    {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ}
    {w : J → Site → ℝ} {j : J → Fin 2} {z b L : ℝ} {T : (J → ℝ) → Law B}

theorem expected_sq {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : I → Law A) (X : I → A → E) (hw : ∀ i a, ‖X i a‖ ≤ b) :
    ‖expected p X - expected q X‖ ^ 2 ≤
      charge I b * ∑ i, Draw.variation (p i) (q i) ^ 2 := by
  rw [expected,expected,← Finset.sum_sub_distrib]
  have h := (norm_sum_le (Finset.univ : Finset I) _).trans (Finset.sum_le_sum fun i _ =>
    center_change (p i) (q i) (X i) (hw i))
  rw [← Finset.mul_sum] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => Draw.variation (p i) (q i))
  rw [Finset.card_univ] at hs
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg b)).trans_eq (by unfold charge; ring)

theorem rough (ht : ∀ a, Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ d, ∀ x ∈ box m, |w d x * z| ≤ b)
    (hp : Draw.Marker P H F) (hq : Draw.Marker Q H G) (j : J → Fin 2)
    (i : Site) (σ : Ω) :
    let U := average o l m F z w j i σ
    let V := average o l m G z w j i σ
    let K := Draw.step m H z w j T
    ((one P m K).output.distance (one Q m K).output i σ)^2 ≤
      2 * Draw.variation (T U) (T V)^2 +
      fee B J ↥(box m) L b * ∑ u : ↥(box m), (P.distance Q (child m i u) σ)^2 := by
  have hh (d : J) (u : ↥(box m)) : |scaled m w z d u| ≤ b := hw d _ u.property
  have hc := expected_sq (laws P m i σ) (laws Q m i σ) (column (scaled m w z) (H ∘ j))
    (column_le _ _ hb hh (fun d => hp.bounded (j d)))
  rw [expected_eq hp,expected_eq hq] at hc
  intro U V K
  rw [fee,add_mul,mul_assoc (linear _ _ _ _),← add_assoc]
  exact (actual ht hb hw hp hq j i σ).trans <|
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc
      (linear_nonneg _ _ _ (charge_nonneg _ _)))) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
