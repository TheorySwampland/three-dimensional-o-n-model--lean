module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Paid

/-! The pure signal correction is of bounded variation. Its clock uses the current
diagonal prices, which are predictable, and the path uses their common majorants.
See work/deficit.md, discrete remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

theorem charged_extra (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D ≥ 1, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ},
      Λ.A = A → Inputs P J ℓ v g C E → D*a ≤ 1/10000 →
      ∀ I I' : Mark R, Charged P J I I' 1 1 (D*a*(C*C))
        (fun j ξ x y => T.extraTable Q j ξ x y (v j ξ)) := by
  obtain ⟨D,hD,h₀⟩ := extra_norm hA hC
  refine ⟨D,hD,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B E a P v g}
    hΛ h hsmall I I' => ?_⟩
  obtain ⟨b,hb,_,hs⟩ := h.majorants.snapshot P.tame
  let x (j : Fin K) (ξ : Record K) :=
    10000 * (D * price Λ)^2 * (T.mean j.val ξ (fun ω => v j ξ ω^2)) *
      (diagonalPrice T Q site m J Λ j ξ I * diagonalPrice T Q site m J Λ j ξ I')
  have hp := Lift.price_pos Λ
  have ha := h.nonneg
  have he := h.energy
  have h₁ : D * price Λ * E ≤ D*a := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.budget (by positivity)
  have h₂ : 10000 * (D * price Λ)^2 * E^2 ≤ D*a := by
    rw [mul_assoc,← mul_pow]
    have h₃ := h₁.trans hsmall
    have h₄ : 0 ≤ D * price Λ * E := by positivity
    exact le_trans (by nlinarith : 10000 * (D * price Λ * E)^2 ≤ D * price Λ * E) h₁
  have hf := ((hb I).mul h.positive h.common h.common (hb I')).scale h.positive
    (by positivity : 0 ≤ D*a)
  refine charged_variation (x := x) ?_ ?_ ?_ hf ?_
  · intro j ξ
    exact mul_nonneg (mul_nonneg (by positivity) (T.mean_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · intro j ξ ξ' hh
    simp only [x,diagonalPrice,T.known_pair Q j.val ξ ξ' hh,T.known_mean j.val hh,
      h.shift_known j ξ ξ' hh]
  · intro j ξ hj
    exact h₀ hΛ h.layout (hs ξ j hj).actual (h.tame j ξ) (S.small ξ j hj)
      ((mul_le_mul_of_nonneg_left (h.variance_le ξ j hj) (by positivity)).trans
        (h₁.trans hsmall)) I I'
  · intro ξ
    have ht (j : Fin K) (hj : j.val < S.time ξ) :
        x j ξ ≤ 10000 * (D * price Λ)^2 * (T.mean j.val ξ (fun ω => v j ξ ω^2)) *
          (b I ξ * b I' ξ) := by
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (by positivity) (T.mean_nonneg fun _ => sq_nonneg _))
      exact mul_le_mul ((hs ξ j hj).bound I) ((hs ξ j hj).bound I')
        (Real.sqrt_nonneg _) ((hb I).nonneg ξ)
    refine (sum_le_sum fun j hj => ht j (mem_filter.mp hj).2).trans ?_
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (h.paid ξ)
      (by positivity)).trans h₂) (mul_nonneg ((hb I).nonneg ξ) ((hb I').nonneg ξ))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
