module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Ring

/-! The uniform bounds of the two-bit entrance turn square bounds
for the fields into square bounds for the probability rows and
an absolute first moment for their signed velocity difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open MeasureTheory Recovery.Letter Recovery.Layer.Match
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A]

def coinLaw (b : Law A) (e : Tag.Gain) (freq : ℝ) (x : Fin 2 → ℝ) : Law (A × Tag.Bits) :=
  e.response b b freq x

def coinDerivative (b : Law A) (e : Tag.Gain) (freq : ℝ) (x v : Fin 2 → ℝ) (a : A × Tag.Bits) : ℝ :=
  fderiv ℝ (fun u => (coinLaw b e freq u).mass a) x v

private theorem coin_analytic (b : Law A) (e : Tag.Gain) (freq : ℝ) (a : A × Tag.Bits)
    (x : Fin 2 → ℝ) : AnalyticAt ℝ (fun y => (coinLaw b e freq y).mass a) x :=
  e.response_analytic b (T := fun _ => b) (f := id)
    (fun _ => analyticAt_const) analyticAt_id freq a

theorem coinDerivative_continuous (b : Law A) (e : Tag.Gain) (freq : ℝ) (a : A × Tag.Bits) :
    Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => coinDerivative b e freq p.1 p.2 a) :=
  ((show AnalyticOnNhd ℝ (fun y => (coinLaw b e freq y).mass a) Set.univ from
    fun x _ => coin_analytic b e freq a x).contDiff (n := 1)).continuous_fderiv_apply (by norm_num)

theorem coin_estimate (ν : ProbabilityMeasure Ω) (b : Law A) (e : Tag.Gain) (freq : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {X Y V W : Ω → Fin 2 → ℝ} {R h : ℝ}, 1 ≤ R → 0 ≤ h →
      Continuous X → Continuous Y → Continuous V → Continuous W →
      Square ν (fun σ => ‖W σ‖) R →
      Square ν (fun σ => ‖X σ-Y σ‖) (R*h^2) →
      Square ν (fun σ => ‖V σ-W σ‖) (R*h^2) →
      Square ν (fun σ => Draw.variation (coinLaw b e freq (X σ)) (coinLaw b e freq (Y σ)))
          (C*R*h^2) ∧
        Square ν (fun σ => ∑ a, |coinDerivative b e freq (Y σ) (W σ) a|) (C*R) ∧
        (∫ σ, ∑ a,
          |coinDerivative b e freq (X σ) (V σ) a - coinDerivative b e freq (Y σ) (W σ) a|
          ∂ν.toMeasure) ≤ C*R*h := by
  obtain ⟨L,hL,hvariation,hfirst,hdifference⟩ := coin b e freq
  let C := max 1 (max (L^2) (2*L))
  have hC₁ : L^2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 2*L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro X Y V W R h hR hh hX hY hV hW hWs hXY hVW
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let F := coinLaw b e freq
  let D := coinDerivative b e freq
  have hF (a : A × Tag.Bits) : Continuous (fun u => (F u).mass a) :=
    continuous_iff_continuousAt.mpr fun x => (coin_analytic b e freq a x).continuousAt
  have hD (a : A × Tag.Bits) :
      Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => D p.1 p.2 a) :=
    coinDerivative_continuous b e freq a
  have hsquare {U G : Ω → ℝ} {M : ℝ} (hs : Square ν G M) (hc : Continuous U)
      (hu : ∀ σ, 0 ≤ U σ) (hg : ∀ σ, U σ ≤ L*G σ) : Square ν U (L^2*M) := by
    refine ⟨hc,(integral_mono ((hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      (hs.integrable.const_mul (L^2)) (fun σ => ?_)).trans ?_⟩
    · change (U σ)^2 ≤ L^2*(G σ)^2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hu σ) (hg σ) 2
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs.bound (sq_nonneg _)
  have hvar : Square ν (fun σ => Draw.variation (F (X σ)) (F (Y σ))) (L^2*(R*h^2)) :=
    hsquare hXY
      (continuous_finsetSum _ fun a _ => (((hF a).comp hX).sub ((hF a).comp hY)).abs)
      (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun σ => hvariation (X σ) (Y σ))
  have hvel : Square ν (fun σ => ∑ a, |D (Y σ) (W σ) a|) (L^2*R) :=
    hsquare hWs (continuous_finsetSum _ fun a _ => ((hD a).comp (hY.prodMk hW)).abs)
      (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun σ => hfirst (Y σ) (W σ))
  refine ⟨hvar.mono (by
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hR₀ (sq_nonneg _))),
    hvel.mono (mul_le_mul_of_nonneg_right hC₁ hR₀),?_⟩
  let U (σ : Ω) := ‖V σ-W σ‖
  let G (σ : Ω) := ‖X σ-Y σ‖*‖W σ‖
  have hU : (∫ σ, U σ ∂ν.toMeasure) ≤ R*h := by
    have hconst : Integrable (fun _ : Ω => (1:ℝ)^2) ν.toMeasure := integrable_const _
    have hb := abs_integral_mul_le_sqrt hVW.integrable hconst
    have hb' : (∫ σ, U σ ∂ν.toMeasure) ≤ Real.sqrt (∫ σ, (U σ)^2 ∂ν.toMeasure) := by
      simpa only [U,mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] using
        (le_abs_self (∫ σ, U σ * (1:ℝ) ∂ν.toMeasure)).trans hb
    refine hb'.trans ((Real.sqrt_le_sqrt hVW.bound).trans ?_)
    rw [Real.sqrt_mul hR₀,Real.sqrt_sq hh]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr hR)) hh
  have hG : (∫ σ, G σ ∂ν.toMeasure) ≤ R*h := by
    have hb := (le_abs_self _).trans (abs_integral_mul_le_sqrt hXY.integrable hWs.integrable)
    refine hb.trans ((mul_le_mul (Real.sqrt_le_sqrt hXY.bound) (Real.sqrt_le_sqrt hWs.bound)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul hR₀,Real.sqrt_sq hh,mul_right_comm,Real.mul_self_sqrt hR₀]
  have hiU : Integrable U ν.toMeasure :=
    hVW.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hiG : Integrable G ν.toMeasure :=
    (hXY.continuous.mul hWs.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcont : Continuous (fun σ => ∑ a, |D (X σ) (V σ) a - D (Y σ) (W σ) a|) :=
    continuous_finsetSum _ fun a _ =>
      (((hD a).comp (hX.prodMk hV)).sub ((hD a).comp (hY.prodMk hW))).abs
  calc
    _ ≤ ∫ σ, L*(U σ+G σ) ∂ν.toMeasure :=
      integral_mono (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hiU.add hiG).const_mul L) (fun σ => hdifference (X σ) (Y σ) (V σ) (W σ))
    _ = L*((∫ σ, U σ ∂ν.toMeasure)+(∫ σ, G σ ∂ν.toMeasure)) := by
      rw [integral_const_mul,integral_add hiU hiG]
    _ ≤ L*(R*h+R*h) := mul_le_mul_of_nonneg_left (add_le_add hU hG) hL
    _ = (2*L)*(R*h) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hR₀ hh)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
end
