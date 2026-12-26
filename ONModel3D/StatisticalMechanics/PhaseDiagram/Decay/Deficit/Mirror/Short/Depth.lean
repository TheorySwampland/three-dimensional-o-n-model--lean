module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short.Covariance

/-! Restrict two comparable depths to their own range. The common grid power can then be chosen equal to the cell exponent. -/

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

variable {Q : ℝ} {g' W' : ℕ}

def Universal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R k K o : ℕ) (P b s ε η : ℝ) : Prop :=
  ∀ g W : ℕ, Rough.Scales g W R s → Source.gain * b ≤ (R/W:ℝ)^ε →
    ∀ B f n : ℕ, ∀ A : Layout B f, A.Good g W R k K ε b →
    ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), (#D:ℝ) ≤ 2*(R/W:ℝ)^s →
    Bounds A i j ν R g W k K o P b s ε η r D

def price (P X ε η : ℝ) (m : ℕ) := (P * X^(16000*(ε+η)))^m

theorem price_nonneg (hP : 1 ≤ P) (hx : 1 ≤ X) (ε η : ℝ) (m : ℕ) :
    0 ≤ price P X ε η m := by unfold price; positivity

theorem pair_price (hx : 1 ≤ X) (hy : 1 ≤ Y) (hxy : Y ≤ X^2)
    (he : 0 ≤ ε) (hη : 0 ≤ η) (hP : 1 ≤ P) (hQ : 10000*P ≤ Q) :
    Pair.price P Y ε η ≤ price Q X ε η 2 := by
  rw [price,mul_pow,Pair.price]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hQ _)
    ((Real.rpow_le_rpow (by positivity) hxy (by positivity)).trans_eq ?_)
    (by positivity) (sq_nonneg _)
  have hx' := zero_le_one.trans hx
  rw [← Real.rpow_natCast_mul hx',← Real.rpow_mul_natCast hx']
  congr 1
  push_cast
  ring

theorem local_scales (hs : Rough.Scales g W R s) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hg : g ≤ g') (hw : W' ≤ W) (hgw : g' ≤ W') (hr : W' ≤ Position.band K * g')
    (hx : (Position.band K:ℝ) ≤ (R/W:ℝ)^ε) :
    Rough.Scales g' W' R ε ∧ (R/W:ℝ)^ε ≤ (R/W':ℝ)^ε := by
  have h₀ := hs.g_one.trans hg
  have hw' : 0 < (W':ℝ) := by exact_mod_cast h₀.trans hgw
  have hh := Real.rpow_le_rpow (show 0 ≤ (R/W:ℝ) by positivity)
    (div_le_div_of_nonneg_left (show (0:ℝ) ≤ R by positivity) hw' (Nat.cast_le.2 hw)) he
  refine ⟨⟨h₀,h₀.trans hgw,hw.trans hs.le,he,he₁,?_⟩,hh⟩
  have hR : 0 < (R:ℝ) := by exact_mod_cast hs.w_one.trans hs.le
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  have h₁ : (W':ℝ) ≤ Position.band K * (g':ℝ) := by exact_mod_cast hr
  exact h₁.trans (mul_le_mul_of_nonneg_right (hx.trans hh) (by positivity))

theorem restricted (h : A.Good g W R k K ε b) (hs : Rough.Scales g W R s)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hη : 0 ≤ η)
    (heq : Universal i j ν R k K o P b ε ε η) (hP : 1 ≤ P) (hQ : 10000*P ≤ Q)
    (hk : 200 ≤ ε*k) (hm : 4 ≤ o) (hx : (Position.band K:ℝ) ≤ (R/W:ℝ)^ε)
    (hu : 24*(room K b:ℝ) ≤ (R/W:ℝ)^ε) (hb : Source.gain * b ≤ (R/W:ℝ)^ε)
    (hd : #D = 2) (ho : ∀ a ∈ D, a ∉ A.except n)
    (hg : g ≤ g') (hw : W' ≤ W) (hgw : g' ≤ W') (hr : W' ≤ Position.band K * g')
    (hl : ∀ a ∈ D, g' ≤ depth A r a ∧ depth A r a ≤ W') :
    |A.block i j ν R K r D| ≤ price Q (R/W:ℝ) ε η #D := by
  obtain ⟨B',A',r',h',ho',he'⟩ := Restrict.result (i := i) (j := j) (ν := ν) h hd ho hg hw hl
  obtain ⟨hs',hh⟩ := local_scales hs he he₁ hg hw hgw hr hx
  have hd' : (#D:ℝ) ≤ 2*(R/W':ℝ)^ε := by
    rw [hd]
    push_cast
    linarith [Real.one_le_rpow hs'.ratio he]
  have h₁ := heq g' W' hs' (hb.trans hh) B' f n A' h' r' D hd'
  rw [he',hd]
  exact (Pair.result h₁ hd ho' he hη hk hm (hu.trans hh)).trans
    (pair_price hs.ratio hs'.ratio (hs.depth (hg.trans hgw)) he hη hP hQ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short
end
