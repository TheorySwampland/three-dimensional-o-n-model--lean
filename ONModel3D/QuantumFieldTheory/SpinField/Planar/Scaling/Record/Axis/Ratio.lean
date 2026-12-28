module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! Transfer an axial second-harmonic record back to the ordinary
susceptibility. At the maximizer of the smoothed density, comparing
the two envelopes bounds the distance to the terminal index.
Consequently the two histories have the same terminal radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open NonGaussian Threshold Qualification Budget Long.Range
open IntegerCharge.Growth.History

variable {ν : State} {σ C δ A : ℝ}

theorem mass_of_harmonic (hν : IsFreeBoundaryState betaChi ν)
    (hσ : 0 ≤ σ) (hσ' : σ < 3) (hC : 0 < C) :
    ∃ D : ℝ, ∀ j : ℕ, Charge.Regular (amplitude ν) (-σ) C (2^j) →
      ∀ i ≤ j, (3-σ) * ((j : ℝ)-i) - D ≤ mass ν j - mass ν i := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hσ'
  have hr := hσ.trans hρ.le
  obtain ⟨B,_,hb⟩ := IntegerCharge.Growth.History.ratio hν hr hρ'
  let T := B + Real.logb 2 C
  refine ⟨T + 3 * (T / (ρ-σ)),fun j hj => ?_⟩
  have hs (i : ℕ) (hi : i ≤ j) :
      smooth (density ν) ρ i ≤ smooth (density ν) ρ j + T + σ * ((j : ℝ)-i) := by
    have hu : smooth (charge ν) ρ i ≤
        charge ν j + Real.logb 2 C + σ * ((j : ℝ)-i) := by
      refine smooth_le_iff.mpr fun k hk => ?_
      have hh := regular_log (amplitude_pos hν) hC hj (hk.trans hi)
      unfold charge
      linarith only [hh,mul_le_mul_of_nonneg_right hρ.le
        (sub_nonneg.mpr (Nat.cast_le.mpr hk : (k : ℝ) ≤ i))]
    have hd := hb i j hi
    unfold loss at hd
    unfold T
    linarith only [hd,hu,le_smooth (charge ν) ρ j]
  obtain ⟨k,hk,_,he⟩ := smooth_at (density ν) ρ j
  have ht : (j : ℝ) - k ≤ T / (ρ-σ) := by
    rw [le_div_iff₀ (sub_pos.mpr hρ)]
    linarith only [he,hs k hk,le_smooth (density ν) ρ k]
  have hm : mass ν k ≤ mass ν j :=
    dyadicLog_mono (boxSum_pos hν) (boxSum_mono hν) hk
  intro i hi
  have hu := (le_smooth (density ν) ρ i).trans (hs i hi)
  rw [he] at hu
  unfold density at hu
  linarith only [hu,ht,hm,mul_nonneg hr (sub_nonneg.mpr
    (Nat.cast_le.mpr hk : (k : ℝ) ≤ j))]

/-- A true second-harmonic mass exponent δ yields magnetic history
at exponent (3+δ)/2 with every integer inner radius. -/
theorem ordinary_of_charge (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hδ' : δ < 3) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j) →
      Charge.Regular (boxSum ν) ((3+δ)/2) C (2^j) := by
  obtain ⟨K,hK,hk⟩ := harmonic_history hν hδ hA
  obtain ⟨D,hd⟩ := mass_of_harmonic hν
    (show 0 ≤ (3-δ)/2 by linarith only [hδ']) (by linarith only [hδ]) hK
  refine ⟨(2 : ℝ)^(D+(3+δ)/2),by positivity,fun j hj => ?_⟩
  apply regular_of_log (boxSum_pos hν) (boxSum_mono hν) (by positivity)
  intro i hi
  change mass ν i - mass ν j ≤ _
  linarith only [hd j (hk _ hj) i hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
