module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Line
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Remove the common error before averaging over the two sample
sets. Only nonnegative four-point sums are enlarged to the whole
window, so the error does not acquire either density factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Split Triple
open Fusion (Slope)

variable {ν : State} {ρ : Slope} {K δ D F ε : ℝ} {i : ℕ} {P Q Y : Finset Site}

private theorem mean_le (hδ : 0 < δ) (hF : 0 < F) (hp : δ * vol i ≤ P.card)
    (hi : P ⊆ region i) (f : Site → ℝ) (hn : ∀ x, 0 ≤ f x) {W : ℝ}
    (hw : ∀ x ∈ P, W ≤ F * vol i * f x) :
    W ≤ F / δ * ∑ x ∈ region i, f x := by
  have hc : 0 < (P.card : ℝ) := (mul_pos hδ (vol_pos i)).trans_le hp
  have h₁ := Finset.card_nsmul_le_sum P _ W hw
  rw [nsmul_eq_mul,← Finset.mul_sum] at h₁
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg hi (f := f) (fun x _ _ => hn x)
  have h₃ : F * vol i ≤ (P.card : ℝ) * (F/δ) := by
    rw [← mul_div_assoc,le_div_iff₀ hδ]
    exact (show F * vol i * δ = δ * vol i * F by ring).le.trans
      (mul_le_mul_of_nonneg_right hp hF.le)
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc]
  exact h₁.trans (mul_le_mul h₃ h₂ (Finset.sum_nonneg fun x _ => hn x) (by positivity))

theorem average (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (hD : 0 < D) (hF : 0 < F)
    (hp : δ * vol i ≤ P.card) (hq : δ * vol i ≤ Q.card) (hy : δ * vol i ≤ Y.card)
    (ha : ∀ u ∈ P, ∀ v ∈ Q, Fusion.Estimate.Apart (2^i) δ u v Y)
    (h : Line ρ ν K D F ε i P Q Y) :
    Pay ρ ν K δ ((F/δ+D)/δ) ε i Y := by
  have hv := vol_pos i
  obtain ⟨a,ha'⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ hv).trans_le hp))
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ hv).trans_le hq))
  have hP : P ⊆ region i := fun u hu => (ha u hu b hb).left
  have hQ : Q ⊆ region i := fun v ht => (ha a ha' v ht).right
  have hn := (ha a ha' b hb).near
  have hY : Y ⊆ region i := hn.trans (Critical.Cut.box_subset (by omega))
  refine ⟨hy,hn,?_⟩
  intro j x t L hf
  have hr := rate_pos hν i
  let W := (∑ y ∈ Y, U ν x t y y) / rate ν i - ε * vol i * L
  have hrow (u : Site) (hu : u ∈ P) :
      W ≤ (F/δ+D) * ∑ y ∈ region i, U ν x t u y := by
    have hs : W - D * (∑ y ∈ Y, U ν x t u y) ≤ F/δ * ∑ y ∈ region i, U ν x t u y := by
      refine mean_le hδ hF hq hQ (U ν x t u) (nonneg hν x t u) fun v ht => ?_
      exact sub_le_iff_le_add.mpr
        (sub_le_iff_le_add.mpr ((div_le_iff₀' hr).mpr (h u hu v ht hf)))
    rw [add_mul]
    exact (sub_le_iff_le_add.mp hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => nonneg hν _ _ _ _)) hD.le))
  have ht : vol i * W ≤ (F/δ+D)/δ * window ν i x t := by
    refine mean_le hδ (by positivity) hp hP (fun u => ∑ y ∈ region i, U ν x t u y)
      (fun _ => Finset.sum_nonneg fun _ _ => nonneg hν _ _ _ _) fun u hu => ?_
    exact (mul_le_mul_of_nonneg_left (hrow u hu) hv.le).trans_eq (by ring)
  rw [← div_le_iff₀' hr,mul_div_assoc]
  unfold W at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
