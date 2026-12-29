module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Vector

/-! A strict loss of norm on an upper-edge patch gives a positive
term in the modular form. The opposite-edge pole and the slope
at the lower center are allowed to move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter Set Strip MeasureTheory Projection.Axis
open scoped Real Topology InnerProductSpace

def price (ε : ℝ) := 3*ε + (ε + 3*ε*Half.allowance) / (2*π)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem vector {c K ε a : ℝ} {H Z : ℝ → ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (hH : Continuous H) (hl : H 0 = 0) (hr : H 1 = 0)
    (h : ∀ r, Z (top c r) ≤ Z 0 - a * H r) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (A : ClosedSubmodule ℝ E) (X : ℂ → E) (V : E) (L b : ℝ),
      Endpoint A (X 0) → Half.Bounded X → (∀ t : ℝ, X t ∈ A) →
      HasDerivAt (fun t : ℝ => X t) V 0 →
      L - ε ≤ (⟪X 0,V⟫_ℂ).im → |b| ≤ ε →
      (∀ t : ℝ, ‖X t‖ ^ 2 ≤ ‖X 0‖ ^ 2 + b * base t + ε * base t ^ 2) →
      (∀ t : ℝ, ‖X (t + π * Complex.I)‖ ^ 2 ≤ K) →
      (∀ t : ℝ, δ ≤ |ratio t-c| → ‖X (t + π * Complex.I)‖ ^ 2 - ‖X 0‖ ^ 2 ≤
        Z (top c (ratio t)) - Z 0 + 2*ε) →
      (a * (∫ r in Ioo (0:ℝ) 1, H r))/(2*π) - price ε ≤ form A (X 0) - L := by
  obtain ⟨δ,hδ,g,hg,hc',hr'⟩ := cut (K := K) hc hH hl hr h he
  refine ⟨δ,hδ,?_⟩
  intro A X V L b he' hx ha hd hL hb hlow hup hu
  have ht : Half.Shifted A (X 0) 1 L 0 (3*ε) (fun _ => 0) g := by
    refine ⟨b,X,V,rfl,he',hx,ha,hd,by linarith only [he,hL],?_,?_⟩
    · intro t
      linarith only [hlow t,mul_nonneg he.le (sq_nonneg (base t))]
    intro t
    have hi := ratio_mem t
    have hn : |1-2*ratio t| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hi.2],by linarith only [hi.1]⟩
    have hy : |b * (1-2*ratio t)| ≤ ε :=
      (abs_mul ..).trans_le ((mul_le_of_le_one_right (abs_nonneg _) hn).trans hb)
    have hv := hr' _ hi _ ((sub_le_self _ (sq_nonneg _)).trans (hup t)) (hu t)
    linarith only [(abs_le.mp hy).1,hv]
  have hf := ht.lower one_pos hg
  rw [div_one] at hf
  have hp : 0 < 2*π := by positivity
  unfold price
  have hdiv := div_le_div_of_nonneg_right hc' hp.le
  rw [sub_div] at hdiv
  rw [add_div] at hf ⊢
  linarith only [hf,hdiv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
end
