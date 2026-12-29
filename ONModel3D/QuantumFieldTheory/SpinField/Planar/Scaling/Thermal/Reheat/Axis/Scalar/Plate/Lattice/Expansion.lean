module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import Mathlib.Tactic.Ring

/-! The change in reflected square under subtraction of a magnetic
polynomial is determined by its measured cross term and its Gram limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X : ℕ → Ω → ℝ} {f : Probe → ℂ}

theorem measured.cross (h : measured b a z X f) (hc : ∀ᶠ k in atTop, Continuous (X k))
    (c : Probe →₀ ℝ) :
    Tendsto (fun k => ∫ σ, X k σ * polynomial (a k) (z k) c (σ ∘ θ)
      ∂(XY.freeState (b k)).toMeasure) atTop
      (𝓝 (Finsupp.linearCombination ℂ f (lift c)).re) := by
  have ht : Tendsto (fun k => ∑ p ∈ c.support, (c p : ℂ) *
      ((∫ σ, X k σ * value (a k) (z k) p σ ∂(XY.freeState (b k)).toMeasure : ℝ) : ℂ))
      atTop (𝓝 (Finsupp.linearCombination ℂ f (lift c))) := by
    simp only [lift,map_sum,Finsupp.linearCombination_single,smul_eq_mul]
    exact tendsto_finsetSum _ fun p _ => (h p).const_mul (c p : ℂ)
  refine ((Complex.continuous_re.tendsto _).comp ht).congr' ?_
  filter_upwards [hc] with k hk
  let μ := (XY.freeState (b k)).toMeasure
  have he (σ : Ω) : polynomial (a k) (z k) c (σ ∘ θ) =
      ∑ p ∈ c.support, c p * value (a k) (z k) p σ := by
    change (∑ p ∈ c.support, c p * value (a k) (z k) p (reflect (reflect σ))) = _
    rw [reflect_involutive σ]
  have hi (p : Probe) : Integrable (fun σ => c p * (X k σ * value (a k) (z k) p σ)) μ :=
    ((hk.mul (continuous_value _ _ p)).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [Function.comp_apply,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]
  simp_rw [he,Finset.mul_sum,mul_left_comm (X k _)]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [integral_const_mul,μ]

private theorem square_sub (b : Length.Band) {U V : Ω → ℝ} (hU : Continuous U) (hV : Continuous V) :
    square b (U-V) - square b U =
      square b V - 2 * (∫ σ, U σ * V (σ ∘ θ) ∂(XY.freeState b).toMeasure) := by
  let μ := (XY.freeState b).toMeasure
  have int_mul {F G : Ω → ℝ} (hF : Continuous F) (hG : Continuous G) :
      Integrable (fun σ => F σ * G (reflect σ)) μ :=
    (hF.mul (hG.comp continuous_reflect)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hUV : (∫ σ, V σ * U (reflect σ) ∂μ) = ∫ σ, U σ * V (reflect σ) ∂μ := by
    calc
      _ = ∫ σ, V (reflect σ) * U (reflect (reflect σ)) ∂μ :=
        (integral_reflect b (hV.mul (hU.comp continuous_reflect))).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun σ =>
        (congrArg (fun τ => V (reflect σ) * U τ) (reflect_involutive σ)).trans (mul_comm _ _))
  change (∫ σ, (U σ - V σ) * (U (reflect σ) - V (reflect σ)) ∂μ) -
      (∫ σ, U σ * U (reflect σ) ∂μ) = _
  simp only [square,sub_mul]
  simp only [mul_sub]
  erw [integral_sub ((int_mul hU hU).sub (int_mul hU hV))
    ((int_mul hV hU).sub (int_mul hV hV)),
    integral_sub (int_mul hU hU) (int_mul hU hV),
    integral_sub (int_mul hV hU) (int_mul hV hV),hUV]
  change (_ : ℝ) = (∫ σ, V σ * V (reflect σ) ∂μ) - 2 * (∫ σ, U σ * V (reflect σ) ∂μ)
  ring

variable {S : LatticeFamily} {Q : FieldLaw 2}

theorem measured.expand (h : measured b a z X f) (hR : Realization S b a z Q)
    (hS : IsRawField S) (B : Scalar.Reflection Q) (hn : ∀ᶠ k in atTop, negative (X k))
    (c : Probe →₀ ℝ) :
    Tendsto (fun k => square (b k) (X k - polynomial (a k) (z k) c) - square (b k) (X k))
      atTop (𝓝 (‖Finsupp.linearCombination ℂ B.vector (lift c)‖^2 -
        2 * (Finsupp.linearCombination ℂ f (lift c)).re)) := by
  let V := Finsupp.linearCombination ℂ B.vector (lift c)
  let Y (k : ℕ) := polynomial (a k) (z k) c
  have hy (k : ℕ) : Continuous (Y k) := continuous_polynomial (a k) (z k) c
  have hp : measured b a z Y (fun p => ⟪V,B.vector p⟫_ℂ) := polynomial_limit hR hS B c
  have hs := measured.cross hp (Eventually.of_forall hy) c
  have he : Finsupp.linearCombination ℂ (fun p => ⟪V,B.vector p⟫_ℂ) (lift c) = ⟪V,V⟫_ℂ := by
    change _ = ⟪V,Finsupp.linearCombination ℂ B.vector (lift c)⟫_ℂ
    simp only [lift,map_sum,Finsupp.linearCombination_single,inner_sum,inner_smul_right,smul_eq_mul]
  rw [he] at hs
  change Tendsto (fun k => square (b k) (Y k)) atTop (𝓝 (RCLike.re ⟪V,V⟫_ℂ)) at hs
  rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at hs
  refine (hs.sub ((measured.cross h (hn.mono fun _ hk => hk.1) c).const_mul 2)).congr' ?_
  filter_upwards [hn] with k hk
  exact (square_sub (b k) hk.1 (hy k)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
