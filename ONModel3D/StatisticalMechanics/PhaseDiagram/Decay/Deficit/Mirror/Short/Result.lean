module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short.Case

/-! A uniform two-label estimate using the small cell exponent in the comparable-depth case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short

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

open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {Q U β : ℝ}

theorem tiny_price (hX : 1 ≤ X) (hP : 1 ≤ P) (hQ : 392*P ≤ Q)
    (he : 0 ≤ ε) (hη : 0 ≤ η) (m : ℕ) : Strong.tiny P X m ≤ price Q X ε η m := by
  have hx := zero_le_one.trans hX
  rw [Strong.tiny,price,mul_pow Q,← Real.rpow_mul_natCast hx]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hQ _)
    (Real.rpow_le_rpow_of_exponent_le hX
      (le_trans (neg_nonpos.2 (Nat.cast_nonneg _)) (by positivity)))
    (by positivity) (by have : 0 ≤ Q := le_trans (by positivity) hQ; positivity)

theorem control (h : Setting β ν i j)
    (hs : Rough.Scales g W R s) (hs₀ : s ≤ 0.0001)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ho : 4 ≤ o) (hK : 0 < K) (hk : 200 ≤ ε*k)
    (hP : 1 ≤ P) (hU : 1 ≤ U) (hQ : 392*P ≤ Q) (hQ' : 10000*U ≤ Q)
    (h₁ : Universal i j ν R k K o P b s ε η)
    (h₂ : Universal i j ν R k K o U b ε ε η)
    (hx : (Position.band K:ℝ) ≤ (R/W:ℝ)^ε)
    (hu : 24*(room K b:ℝ) ≤ (R/W:ℝ)^ε) (hb : Source.gain * b ≤ (R/W:ℝ)^ε)
    (hA : A.Good g W R k K ε b) (n : ℕ) :
    Control A i j ν g W R k K ε b n (price Q (R/W:ℝ) ε η) := by
  have hr := Current.signed h.state
  refine ⟨hA,hr.1,hr.2.1,hK,price_nonneg (by linarith) hs.ratio _ _ _,?_,?_⟩
  · intro r D hd t ht
    have hm : (#D:ℝ) ≤ 2*(R/W:ℝ)^s := by
      have hd' : (#D:ℝ) ≤ 2 := by exact_mod_cast hd
      linarith [Real.one_le_rpow hs.ratio hs.nonneg]
    have h₀ := h₁ g W hs hb B f n A hA r D hm
    exact (Strong.alone h₀ hs₀ he' hη' hd hk ht).trans (tiny_price hs.ratio hP hQ he hη _)
  · intro r D hd ht g' W' hg hw hgw hband hl
    exact restricted hA hs he he' hη h₂ hU hQ' hk ho hx hu hb hd ht hg hw hgw hband hl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short
end
