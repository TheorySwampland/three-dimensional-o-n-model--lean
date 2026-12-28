module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic

/-! A positive background on many sites forces at least one large
three-point reading. The proof only uses the marked first moment and
the volume of the near set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark

open MeasureTheory NonGaussian
open Collision (State)
open Collision.Fusion.Estimate (H excess)
open StatisticalMechanics.PhaseDiagram
open Return (Active)

variable {δ c K D d : ℝ}

private theorem absorb {g b P Q T : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hK : 0 < K) (hP : c * (g*b^2) ≤ P + K*b*Q)
    (hQ : Q < c/(4*K) * (g*b)) (hT : P ≤ T + c * (g*b^2)/4) :
    c/2 * (g*b^2) ≤ T := by
  have hs := (mul_le_mul_of_nonneg_left hQ.le (mul_pos hK hb).le).trans_eq
    (by field_simp : K*b*(c/(4*K)*(g*b)) = c*(g*b^2)/4)
  linarith only [hP,hT,hs]

theorem force (hδ : 0 < δ) (hc : 0 < c) (hK : 0 < K) (hD : 0 < D) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ (β : Band) (r : ℕ) (x u v : Site) (Y : Finset Site) (g b : ℝ),
      let ν := XY.freeState (β:ℝ)
      0 < r → 0 < g → 0 < b → Y ⊆ box r → δ * (r:ℝ)^3 ≤ Y.card →
      d ≤ (r:ℝ)^exponent * b → (∀ y ∈ Y, (r:ℝ) ≤ dist x y) →
      Charges ν x u v Y r (D * (g*b) * ((r:ℝ)^exponent * b)^7) →
      (∀ y ∈ Y, c * (g*b^2) ≤ excess ν x u v y + K*b*H ν x y u) →
      a * (g*b) ≤ H ν x u v ∨ ∃ y ∈ Y, a * (g*b) ≤ H ν x y u := by
  obtain ⟨F,hF,hf⟩ := first_bound hD hd (show 0 < δ*c/4 by positivity)
  let a := min (c/(4*K)) (δ*c/(4*F))
  refine ⟨a,by unfold a; positivity,?_⟩
  intro β r x u v Y g b ν hr hg hb hsub hvol hd' hq hs hp
  by_contra! h
  have hβ := in_band β.property
  obtain ⟨Ω,inst,μ,fin,w,hμ,he,hm⟩ := expose hβ.1.le x u v (by positivity) hs hq
    (c * (g*b^2)/4) (by positivity)
  have hl (y) (hy : y ∈ Y) : c/2 * (g*b^2) ≤ ∫ s, w y s ∂μ := by
    have hq' : H ν x y u < c/(4*K) * (g*b) :=
      (h.2 y hy).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    exact absorb hb hg hK (hp y hy) hq' (he y hy)
  have h₁ := Finset.card_nsmul_le_sum Y _ _ hl
  rw [nsmul_eq_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right hvol (show 0 ≤ c/2 * (g*b^2) by positivity)).trans
    (h₁.trans (hf hr hsub (mul_pos hg hb) hb hd' hμ hm))
  have h₃ : H ν x u v < δ*c/(4*F) * (g*b) :=
    h.1.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at h₃
  have h₄ := mul_lt_mul_of_pos_left h₃ (show 0 < (r:ℝ)^3 * b by positivity)
  change δ * (r:ℝ)^3 * (c/2 * (g*b^2)) ≤
    (r:ℝ)^3 * b * (F * H ν x u v + δ*c/4 * (g*b)) at h₂
  linarith only [h₂,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark
