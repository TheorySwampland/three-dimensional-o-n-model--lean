module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source.Cloud
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse

/-!
# Small second moments pass to free cubes

A reading with bounded second moment on the free cube and small second
moment in the full state has a small prediction. The products of windows
have bounded second moments on all larger free cubes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source

open Critical NonGaussian MeasureTheory Filter Set
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Displacement.Fold (side scale count fee fee_le side_moment top)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ k n : ℕ} {l : Fin k → Fin 2}
  {Y : Finset (Fin k → Site)}

theorem side_volume (hν : IsFreeBoundaryState betaChi ν) (hρ : 1 ≤ ρ) (hn : 2 * ρ ≤ 4 * n)
    (i : Fin 2) (a : ℕ) :
    (∫ σ, side ν ρ ρ i σ ^ (2 * a) ∂(freeCube n).toMeasure) ≤ fee a 1 := by
  have hf : side ν ρ ρ i = Signal.field (sites ρ i) (fun _ => (scale ν ρ)⁻¹) i :=
    funext fun σ => side_sites ν ρ i σ
  have hs : sites ρ i ⊆ box (4 * n) := fun x hx => Critical.Cut.box_subset hn (sites_box hx)
  have hw : (fun _ : Site => |(scale ν ρ)⁻¹|) = fun _ => (scale ν ρ)⁻¹ :=
    funext fun _ => abs_of_nonneg (inv_nonneg.mpr (Displacement.Fold.scale_nonneg ν ρ))
  have h₁ := Signal.integral_pow_volume_le hν hs (fun _ => (scale ν ρ)⁻¹) i (2 * a)
  rw [hw] at h₁
  have h₂ := (NonGaussian.Mesh.input_of_free hν).symmetric.swap_integral (sites ρ i)
    (fun _ => (scale ν ρ)⁻¹) i 0 (g := fun x => x ^ (2 * a)) (by fun_prop)
  have he (j : Fin 2) (σ : SpinConfiguration 2) :=
    congrArg (· ^ (2 * a)) (Signal.field_eq_weightedSpin (sites ρ i)
      (fun _ => (scale ν ρ)⁻¹) j σ)
  have h₄ : (∫ σ, Signal.field (sites ρ i) (fun _ => (scale ν ρ)⁻¹) 0 σ ^ (2 * a) ∂ν.toMeasure) =
      ∫ σ, Signal.field (sites ρ i) (fun _ => (scale ν ρ)⁻¹) i σ ^ (2 * a) ∂ν.toMeasure :=
    (integral_congr_ae (.of_forall (he 0))).trans
      (h₂.symm.trans (integral_congr_ae (.of_forall (he i))).symm)
  have h₃ := side_moment hν hρ ρ i (le_refl a) 1
  rw [hf] at h₃ ⊢
  refine (le_abs_self _).trans (h₁.trans (h₄.le.trans (le_trans (le_of_eq ?_) h₃)))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.pow_apply, pow_one]
  exact (abs_of_nonneg (by rw [pow_mul]; positivity)).symm

/-- The second moment of a product of windows. -/
theorem cloud_volume (hν : IsFreeBoundaryState betaChi ν) (hρ : 1 ≤ ρ) (hn : 2 * ρ ≤ 4 * n)
    (hY : Y ⊆ tuples ρ l) :
    (∫ σ, cloud ν ρ l Y σ ^ 2 ∂(freeCube n).toMeasure) ≤ 2 * fee (2 * k) 1 := by
  refine (cloud_square ν hY n).trans ?_
  have hc (i : Fin 2) (a : ℕ) : Integrable (fun σ => side ν ρ ρ i σ ^ (2 * (2 * a)))
      (freeCube n).toMeasure :=
    (((Displacement.Fold.side_compare ν le_rfl i).positive.continuous.pow
      _).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hp := cloud_continuous (l := l) (ρ := ρ) ν subset_rfl
  have hle (i : Fin 2) : fee (2 * count l i) 1 ≤ fee (2 * k) 1 :=
    fee_le (Nat.mul_le_mul_left 2 (Displacement.Fold.count_le l i)) 1
  have hm := integral_mono ((hp.pow 2).integrable_of_hasCompactSupport
      (μ := (freeCube n).toMeasure) (.of_compactSpace _))
    ((hc 0 (count l 0)).add (hc 1 (count l 1))) fun σ => ?_
  · refine hm.trans ?_
    have hs := integral_add (hc 0 (count l 0)) (hc 1 (count l 1))
    refine hs.trans_le ?_
    rw [two_mul (fee (2 * k) 1)]
    exact add_le_add ((side_volume hν hρ hn 0 _).trans (hle 0))
      ((side_volume hν hρ hn 1 _).trans (hle 1))
  · change cloud ν ρ l (tuples ρ l) σ ^ 2 ≤ _
    rw [cloud_pair]
    change (side ν ρ ρ 0 σ ^ count l 0 * side ν ρ ρ 1 σ ^ count l 1) ^ 2 ≤
      side ν ρ ρ 0 σ ^ (2 * (2 * count l 0)) + side ν ρ ρ 1 σ ^ (2 * (2 * count l 1))
    have he (x : ℝ) (a : ℕ) : x ^ (2 * (2 * a)) = ((x ^ a) ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [he, he, mul_pow]
    nlinarith [sq_nonneg ((side ν ρ ρ 0 σ ^ count l 0) ^ 2 - (side ν ρ ρ 1 σ ^ count l 1) ^ 2),
      sq_nonneg ((side ν ρ ρ 0 σ ^ count l 0) ^ 2), sq_nonneg ((side ν ρ ρ 1 σ ^ count l 1) ^ 2)]

/-- Smallness in the full state gives a small prediction. -/
theorem prediction_small {γ c C : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hr : ReverseMoment ν γ c C) {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Observable, Continuous X →
      DependsOn X (box n : Set Site) → (∫ σ, X σ ^ 2 ∂(freeCube n).toMeasure) ≤ B →
        (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ ε ^ 2 → prediction X n ≤ κ := by
  let s := κ / B
  have hs : 0 < s := div_pos hκ hB
  have ht : Tendsto (fun H : ℝ => (1 + 1 / (2 * s)) * (C * Real.exp (-(c * H ^ γ)))) atTop
      (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
      ((tendsto_rpow_atTop hγ).const_mul_atTop hc)
    simpa only [Function.comp_def, mul_zero] using (h.const_mul C).const_mul (1 + 1 / (2 * s))
  obtain ⟨H, hH, hh⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos hκ)))).exists
  let ε := Real.exp (-H)
  have hε : 0 < ε := Real.exp_pos _
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hr, eventually_gt_atTop 0] with n hn hn₀ X hX hd hb he
  have hi {F : Observable} (hF : Continuous F) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
      Integrable F μ.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  let Z (σ : SpinConfiguration 2) : ℝ := min |X σ| 1
  have hZ : Continuous Z := hX.abs.min continuous_const
  have h₀ (σ) : 0 ≤ Z σ := le_min (abs_nonneg _) zero_le_one
  have h₁ (σ) : Z σ ≤ 1 := min_le_right _ _
  have hq : (∫ σ, Z σ ∂ν.toMeasure) ≤ ε := by
    have hm := integral_mono (hi hZ ν)
      (((hi (hX.pow 2) ν).const_mul (1 / (2 * ε))).add (integrable_const (ε / 2))) fun σ => ?_
    · have hs' := integral_add ((hi (hX.pow 2) ν).const_mul (1 / (2 * ε)))
        (integrable_const (ε / 2))
      refine hm.trans (hs'.trans_le ?_)
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
      have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (2 * ε))
      have hz : 1 / (2 * ε) * ε ^ 2 = ε / 2 := by field_simp
      rw [hz] at this
      change 1 / (2 * ε) * (∫ σ, X σ ^ 2 ∂ν.toMeasure) + ε / 2 ≤ ε
      linarith
    · change min |X σ| 1 ≤ 1 / (2 * ε) * X σ ^ 2 + ε / 2
      refine (min_le_left _ _).trans ?_
      rw [← sq_abs, div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) two_ne_zero,
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|X σ| - ε)]
  have hf := hn Z hZ.measurable (fun σ τ h => by simp only [Z, hd h])
    (fun σ => ⟨h₀ σ, h₁ σ⟩) H hH hq
  refine (prediction_le_integral hn₀ hX.measurable (hi hX _)).trans ?_
  have hm := integral_mono (hi hX.abs (freeCube n))
    (((hi hZ (freeCube n)).const_mul (1 + 1 / (2 * s))).add
      ((hi (hX.pow 2) (freeCube n)).const_mul (s / 2))) fun σ => ?_
  · have hs' := integral_add ((hi hZ (freeCube n)).const_mul (1 + 1 / (2 * s)))
      ((hi (hX.pow 2) (freeCube n)).const_mul (s / 2))
    refine hm.trans (hs'.trans_le ?_)
    rw [integral_const_mul, integral_const_mul]
    have h₂ := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 1 + 1 / (2 * s))
    have h₃ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s / 2)
    have h₄ : s / 2 * B = κ / 2 := by
      simp only [s]
      field_simp
    rw [h₄] at h₃
    change (1 + 1 / (2 * s)) * (∫ σ, Z σ ∂(freeCube n).toMeasure) +
      s / 2 * (∫ σ, X σ ^ 2 ∂(freeCube n).toMeasure) ≤ κ
    linarith
  · change |X σ| ≤ (1 + 1 / (2 * s)) * Z σ + s / 2 * X σ ^ 2
    have h₂ : |X σ| ≤ Z σ + |X σ| * Z σ := by
      rcases le_total |X σ| 1 with h | h
      · have hz : Z σ = |X σ| := min_eq_left h
        rw [hz]
        nlinarith [abs_nonneg (X σ)]
      · have hz : Z σ = 1 := min_eq_right h
        rw [hz]
        linarith
    have h₃ : |X σ| * Z σ ≤ 1 / (2 * s) * Z σ + s / 2 * X σ ^ 2 := by
      rw [← sq_abs (X σ)]
      have h₄ : Z σ ^ 2 ≤ Z σ := by nlinarith [h₀ σ, h₁ σ]
      have h₅ : 2 * s * (|X σ| * Z σ) ≤ Z σ + s ^ 2 * |X σ| ^ 2 := by
        nlinarith [sq_nonneg (s * |X σ| - Z σ)]
      have h₆ : 1 / (2 * s) * Z σ + s / 2 * |X σ| ^ 2 =
          (Z σ + s ^ 2 * |X σ| ^ 2) / (2 * s) := by
        field_simp
      rw [h₆, le_div_iff₀ (by positivity)]
      linarith
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source
end
