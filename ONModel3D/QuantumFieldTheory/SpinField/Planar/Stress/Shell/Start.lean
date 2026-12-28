module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Template

/-!
# Uniform prediction of the initial six-pair template

For each fixed ratio K, the width threshold may depend on K. The bound on
the weighted envelope uses one constant for all K and all exponents ε ≥ 0.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
open scoped Topology


open Construction (PredictionComparison)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {c : Part} {ε M : ℝ}

/-- The two estimates needed to start the weighted comparison. -/
structure TemplateEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (c : Part) : Prop where
  initial : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ R : ℕ+ in atTop,
    ((16 * R.val : ℕ) : ℝ) ^ 3 * prediction (template Δ B z R (polarization c)) (16 * R.val) ≤ A
  shell : ∃ E : ℝ, 0 ≤ E ∧ ∀ K : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ h : ℕ,
    2 * (16 * R.val) ≤ h → h ≤ K * (16 * R.val) →
    (h : ℝ) ^ 3 * mirror ν (template Δ B z R (polarization c)) h ≤ E

private theorem initial_segment {A D : ℝ} {X : Observable} {r k : ℕ} (hd : 0 ≤ D)
    (ha : (r : ℝ) ^ 3 * prediction X r ≤ A)
    (hk : k ≤ 2 * r) (hm : prediction X k ≤ D * prediction X r) :
    (k : ℝ) ^ 3 * prediction X k ≤ 8 * D * A := by
  calc
    _ ≤ (2 * (r : ℝ)) ^ 3 * (D * prediction X r) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) _)
          hm (prediction_nonneg X k) (by positivity)
    _ = 8 * D * ((r : ℝ) ^ 3 * prediction X r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- A common bound for every radius between the initial scale and a
fixed multiple of that scale, once the integer width is sufficiently large. -/
theorem TemplateEstimate.prediction_cube (h : TemplateEstimate ν Δ B z c)
    (hs : Detects ν) (hp : PredictionComparison IsBoundedObservable) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∀ᶠ R : ℕ+ in atTop,
      ∀ k : ℕ, 16 * R.val ≤ k → k ≤ K * (16 * R.val) →
        (k : ℝ) ^ 3 * prediction (template Δ B z R (polarization c)) k ≤ M := by
  obtain ⟨A, hA, hi⟩ := h.initial
  obtain ⟨E, hE, he⟩ := h.shell
  obtain ⟨C, hC, htr⟩ := hs.transfers hp (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨D, hD, hd⟩ := hp
  refine ⟨max (8 * D * A) (C * (A + E)), le_max_of_le_left (by positivity), fun K => ?_⟩
  have ht : Tendsto (fun R : ℕ+ => 16 * R.val) atTop atTop :=
    tendsto_atTop_mono (fun R : ℕ+ => Nat.le_mul_of_pos_left R.val (by decide : 0 < 16))
      tendsto_PNat_val_atTop_atTop
  filter_upwards [hi, he K, ht.eventually hd, ht.eventually htr] with R hi' he' hd' ht' k hr hk
  let U := template Δ B z R (polarization c)
  have hu := template_bounded Δ B z R (polarization c)
  have hu' : DependsOn U (box (16 * R.val) : Set Site) :=
    dependsOn_box_mono (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
      (template_dependsOn _ _ _ _ _)
  rcases le_total k (2 * (16 * R.val)) with hkr | hkr
  · exact le_max_of_le_left (initial_segment hD.le hi' hkr (hd' U hu hu' k hr))
  · apply le_max_of_le_right
    have htr' := ht' k hkr U hu hu' E hE
    norm_num only [Real.rpow_ofNat] at htr'
    exact (htr' fun t ht₁ ht₂ => he' _ ht₁ (ht₂.trans hk)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hi' _) hC.le)

theorem TemplateEstimate.predictionBound (h : TemplateEstimate ν Δ B z c)
    (hs : Detects ν) (hp : PredictionComparison IsBoundedObservable) (hε : 0 ≤ ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∀ᶠ R : ℕ+ in atTop,
      PredictionBound ε (16 * R.val) (K * (16 * R.val))
        (template Δ B z R (polarization c)) M := by
  obtain ⟨M, hm, hM⟩ := h.prediction_cube hs hp
  refine ⟨M, hm, fun K => ?_⟩
  filter_upwards [hM K] with R hr
  refine ⟨hm, fun k hk hk' => ?_⟩
  have ht : 0 < ((K * (16 * R.val) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr ((Nat.mul_pos (by decide : 0 < 16) R.pos).trans_le (hk.trans hk'))
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (prediction_nonneg _ _))
    (Real.rpow_le_one (by positivity) ((div_le_one ht).mpr (by exact_mod_cast hk')) hε)).trans
    (hr k hk hk')

theorem templateStart_of_prediction
    (hP : ∀ᶠ K : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      PredictionBound ε (16 * R.val) (K * (16 * R.val)) (template Δ B z R (polarization c)) M)
    (hA : ∀ d : ℝ, 0 < d → ∀ᶠ K : ℕ in atTop, ∀ᶠ R : ℕ+ in atTop,
      |antipodal ν Δ c (template Δ B z R (polarization c)) (K * (16 * R.val)) - 1| ≤ d) :
    TemplateStart ν Δ B z c ε M := by
  intro d hd K₀
  obtain ⟨K, hK, hp, ha⟩ := ((eventually_ge_atTop K₀).and (hP.and (hA d hd))).exists
  exact ⟨K, hK, hp.and ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
