module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Integral

/-! The private sampling estimate at a parent cell uses the second moments on its children. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open MeasureTheory Filter
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (one child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

private theorem integrate_at {A I B : Type} [Fintype A] [Fintype I] [Fintype B]
    {ν : ProbabilityMeasure Ω} {o : Site} {l m : ℕ} {P Q : Sensor A o l}
    {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ}
    {w : I → Site → ℝ} {z b L d : ℝ} {T : (I → ℝ) → Law B}
    (ht : ∀ a, Noise.Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ k, ∀ x ∈ box m, |w k x * z| ≤ b)
    (hf : ∀ j, Continuous (F j)) (hg : ∀ j, Continuous (G j))
    (hp : Draw.Marker P H F) (hq : Draw.Marker Q H G)
    (j : I → Fin 2) (i : Site)
    (hd : ∀ u : ↥(box m), (∫ σ, (P.distance Q (child m i u) σ)^2 ∂ν.toMeasure) ≤ d^2) :
    let U := Noise.average o l m F z w j i
    let V := Noise.average o l m G z w j i
    let K := Draw.step m H z w j T
    (∫ σ, ((one P m K).output.distance (one Q m K).output i σ)^2 ∂ν.toMeasure) ≤
      2 * (∫ σ, Draw.variation (T (U σ)) (T (V σ))^2 ∂ν.toMeasure) +
      Noise.fee B I ↥(box m) L b * Fintype.card ↥(box m) * d^2 := by
  intro U V K
  let g (σ : Ω) := Draw.variation (T (U σ)) (T (V σ))^2
  let a := Noise.fee B I ↥(box m) L b
  let Y (u : ↥(box m)) (σ : Ω) := (P.distance Q (child m i u) σ)^2
  have hu := Noise.average_continuous hf o l m z w j i
  have hv := Noise.average_continuous hg o l m z w j i
  have hc : Continuous g :=
    (continuous_finsetSum _ fun r _ => (((ht r).diff.continuous.comp hu).sub
      ((ht r).diff.continuous.comp hv)).abs).pow 2
  have hg' := hc.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hy (u : ↥(box m)) (_ : u ∈ Finset.univ) : Integrable (Y u) ν.toMeasure :=
    Noise.integrable_square _ _ _ _
  have hs := integrable_finsetSum _ hy
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hg'.const_mul 2).add (hs.const_mul a))
      (.of_forall fun σ => Noise.rough ht hb hw hp hq j i σ)).trans ?_
  rw [integral_add' (hg'.const_mul 2) (hs.const_mul a), integral_const_mul, integral_const_mul,
    integral_finsetSum _ hy, mul_assoc (Noise.fee _ _ _ _ _)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Noise.fee_nonneg ..))
  exact (Finset.sum_le_card_nsmul _ _ (d^2) (fun u _ => hd u)).trans_eq
    (by rw [Finset.card_univ, nsmul_eq_mul])

theorem noise {I B : Type} [Fintype I] [Fintype B] {Δ L : ℝ} {T : (I → ℝ) → Law B}
    (hΔ : Δ < 3/4) (hT : ∀ a, Noise.Control (fun x => (T x).mass a) L)
    (W : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, let z := (width m : ℝ)^Δ
    ∀ {A : Type} [Fintype A] {ν : ProbabilityMeasure Ω} {o : Site} {l : ℕ}
      {P Q : Sensor A o l} {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ}
      {d : ℝ} {w : I → Site → ℝ},
      (∀ k, ∀ x ∈ box m, |w k x| ≤ W/(width m : ℝ)^3) →
      (∀ j, Continuous (F j)) → (∀ j, Continuous (G j)) →
      Draw.Marker P H F → Draw.Marker Q H G →
      (∀ u : ↥(box m), (∫ σ, (P.distance Q (child m 0 u) σ)^2 ∂ν.toMeasure) ≤ d^2) →
      ∀ j : I → Fin 2,
      let U := Noise.average o l m F z w j 0
      let V := Noise.average o l m G z w j 0
      let K := Draw.step m H z w j T
      (∫ σ, ((one P m K).output.distance (one Q m K).output 0 σ)^2 ∂ν.toMeasure) ≤
        2 * (∫ σ, Draw.variation (T (U σ)) (T (V σ))^2 ∂ν.toMeasure) + η * d^2 := by
  filter_upwards [Noise.decay B I L |W| hΔ hη] with m hm
  intro z A _ ν o l P Q H F G d w hw hf hg hp hq hd j
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : 0 ≤ Noise.height |W| Δ m := by unfold Noise.height; positivity
  have he (k) (x) (hx : x ∈ box m) : |w k x * z| ≤ Noise.height |W| Δ m := by
    rw [abs_mul, abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right
      ((hw k x hx).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) hz
  exact (integrate_at hT hb he hf hg hp hq j 0 hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (sq_nonneg d)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
