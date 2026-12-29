module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Seed

/-! Uniform prices in physical units. The source may be signed and
its microscopic price may grow. Both hypotheses are on the original
source, including for a mixed second difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_smul)
open Stress.Fixed.Shell (mirror)
open Stress.Fixed.Construction.Displacement (differences)

theorem scaled_price (ht : Current.BoundedTwist) (p n : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ {a L : ℕ} {B N D : ℝ} {X : Observable}
      {I : List (Fin 3)}, 2 ≤ a → n+4*a < r → 2*r ≤ L →
      0 ≤ B → 0 ≤ N → N ≤ D*L → I.length = n →
      IsBoundedObservable X → DependsOn X (box a : Set Site) →
      (r:ℝ)^(p+n) * prediction X a ≤ (L:ℝ)^p * B →
      (∀ h, r ≤ h → h ≤ L → (h:ℝ)^p * mirror (freeState betaChi) X h ≤ (L:ℝ)^p * B) →
      prediction (N^n • differences I X) L ≤ D^n * (K * B) := by
  obtain ⟨K,hK,hk⟩ := differences_seed ht
  obtain ⟨C,hC,hc⟩ := differences_price ht p n
  let E := 2^n * K + 1
  have he : 0 < E := by unfold E; positivity
  refine ⟨C*E,by positivity,?_⟩
  filter_upwards [hc] with r hr a L B N D X I ha hs hl hb hn hN hi hX hx hu hm
  have h₁ : (r:ℝ)^(p+n) * prediction (differences I X) r ≤ E * ((L:ℝ)^p * B) := by
    have hp := hk ha hX hx I (by omega : I.length+4*a < r)
    rw [hi] at hp
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (r:ℝ)^(p+n))).trans ?_
    rw [← mul_assoc (2^n),mul_left_comm]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hu
      (mul_nonneg (by positivity) (Stress.Fixed.prediction_nonneg ..)) he.le
  have h₂ (h : ℕ) (h₁ : r ≤ h) (h₂ : h ≤ L) :
      (h:ℝ)^p * mirror (freeState betaChi) X h ≤ E * ((L:ℝ)^p * B) :=
    (hm h h₁ h₂).trans (le_mul_of_one_le_left (by positivity)
      (by unfold E; exact le_add_of_nonneg_left (by positivity)))
  have h₃ := hr (by omega : a+n ≤ r) hl (by positivity) hi hX hx h₁ h₂
  rw [pow_add,mul_assoc] at h₃
  have h₄ : (L:ℝ)^n * prediction (differences I X) L ≤ C*E*B := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)^p by
      have : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
      positivity)
    exact h₃.trans_eq (by ring)
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hn.trans hN) hL
  rw [prediction_smul,abs_of_nonneg (by positivity : 0 ≤ N^n)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hN n)
    (Stress.Fixed.prediction_nonneg ..)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
