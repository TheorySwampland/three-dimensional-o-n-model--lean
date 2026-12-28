module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Rough

/-! Integrate the private sampling error on the original spin law.
Only a common second-moment estimate for the row variation on
each child is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open MeasureTheory Layer.Match
open Layer.Band.Tree (one child)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    {o : Site} {l m : ℕ} {P Q : Sensor A o l}
    {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ}
    {w : J → Site → ℝ} {z b L d : ℝ} {T : (J → ℝ) → Law B}
    {ν : ProbabilityMeasure Ω}

theorem integrable_square (ν : ProbabilityMeasure Ω) (P Q : Sensor A o l) (i : Site) :
    Integrable (fun σ => (P.distance Q i σ)^2) ν.toMeasure := by
  simp only [sq]
  exact ((P.distance_test Q i).mul (P.distance_test Q i)).integrable _

theorem integrate (ht : ∀ a, Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ d, ∀ x ∈ box m, |w d x * z| ≤ b)
    (hf : ∀ j, Continuous (F j)) (hg : ∀ j, Continuous (G j))
    (hp : Draw.Marker P H F) (hq : Draw.Marker Q H G)
    (hd : ∀ i, (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) ≤ d^2)
    (j : J → Fin 2) (i : Site) :
    let U := average o l m F z w j i
    let V := average o l m G z w j i
    let K := Draw.step m H z w j T
    (∫ σ, ((one P m K).output.distance (one Q m K).output i σ)^2 ∂ν.toMeasure) ≤
      2 * (∫ σ, Draw.variation (T (U σ)) (T (V σ))^2 ∂ν.toMeasure) +
      fee B J ↥(box m) L b * Fintype.card ↥(box m) * d^2 := by
  intro U V K
  let g (σ : Ω) := Draw.variation (T (U σ)) (T (V σ))^2
  let a := fee B J ↥(box m) L b
  let Y (u : ↥(box m)) (σ : Ω) := (P.distance Q (child m i u) σ)^2
  have hu := average_continuous hf o l m z w j i
  have hv := average_continuous hg o l m z w j i
  have hc : Continuous g :=
    (continuous_finsetSum _ fun r _ => (((ht r).diff.continuous.comp hu).sub
      ((ht r).diff.continuous.comp hv)).abs).pow 2
  have hg' := hc.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hy (u : ↥(box m)) (_ : u ∈ Finset.univ) : Integrable (Y u) ν.toMeasure :=
    integrable_square _ _ _ _
  have hs := integrable_finsetSum _ hy
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hg'.const_mul 2).add (hs.const_mul a))
      (.of_forall fun σ => rough ht hb hw hp hq j i σ)).trans ?_
  rw [integral_add' (hg'.const_mul 2) (hs.const_mul a),integral_const_mul,integral_const_mul,
    integral_finsetSum _ hy,mul_assoc (fee _ _ _ _ _)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (fee_nonneg ..))
  exact (Finset.sum_le_card_nsmul _ _ (d^2) (fun u _ => hd (child m i u))).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
