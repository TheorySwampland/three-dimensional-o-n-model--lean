module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair.Grid

/-! The two-dimensional count pays for both endpoint factors when the two labels live in comparable layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

variable {a e : Tag f n}

def price (P X ε η : ℝ) := (10000*P)^2 * X^(8000*(ε+η)*2)

theorem price_nonneg (hX : 0 ≤ X) (P ε η : ℝ) : 0 ≤ price P X ε η := by
  unfold price
  positivity

theorem comparison (hX : 1 ≤ X) (he : 0 ≤ ε) (hη : 0 ≤ η) (P : ℝ) :
    value P X ε ε η 2 * (2 * ((8*X^ε)^4 * (4000*X^2))) ≤ price P X ε η := by
  have hx := zero_lt_one.trans_le hX
  let v := exponent ε ε η * ((2:ℕ):ℝ) + ε*((4:ℕ):ℝ) + ((2:ℕ):ℝ)
  have h₁ : v ≤ 8000*(ε+η)*2 := by unfold v exponent; push_cast; linarith
  calc
    _ = (32768000*P^2) * X^v := by
      unfold v value
      rw [Real.rpow_add hx _ ((2:ℕ):ℝ),Real.rpow_add hx _ (ε*((4:ℕ):ℝ)),
        Real.rpow_mul_natCast hx.le,Real.rpow_mul_natCast hx.le,Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul (show 32768000*P^2 ≤ (10000*P)^2 by nlinarith [sq_nonneg P])
      (Real.rpow_le_rpow_of_exponent_le hX h₁) (by positivity) (sq_nonneg _)

theorem result (h : Bounds A i j ν R g W k K o P b ε ε η r D)
    (hd : #D = 2) (ho : ∀ a ∈ D, a ∉ A.except n)
    (he : 0 ≤ ε) (hη : 0 ≤ η) (hk : 200 ≤ ε*k) (hm : 4 ≤ o)
    (hu : 24*(room K b:ℝ) ≤ (R/W:ℝ)^ε) :
    |A.block i j ν R K r D| ≤ price P (R/W:ℝ) ε η := by
  obtain ⟨a,e,_,rfl⟩ := card_eq_two.1 hd
  rw [block_sum h.good h.scales.w_one]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun _ hξ => point h hd ho he hk hm hu hξ))).trans ?_
  simp only [factor,← mul_sum]
  have hx := h.scales.ratio
  have hv := value_nonneg (zero_le_one.trans h.one) (zero_le_one.trans hx) ε ε η 2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (weight_sum h.scales (ho a (by simp)) (ho e (by simp)))
      (by positivity)) (by norm_num)) hv).trans (comparison hx he hη P)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair
end
